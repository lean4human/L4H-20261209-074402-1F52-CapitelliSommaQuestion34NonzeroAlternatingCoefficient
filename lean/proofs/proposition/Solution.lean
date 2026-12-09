-- trureturing-ref: 59b15e96458ae1447a920d26fff4f7e1a93dbf6b
import Target
import D5.S3.Combinatorics.Games.CapitelliSommaParityLimits

open D5.S3.Combinatorics.Games.CapitelliSommaAllOddNonconvergence
  (legalMoves winProb winProb_eq b b_recurrence window_step result)
open D5.S3.Combinatorics.Games.CapitelliSommaParityLimits
  (signedPrefixMean parityLimits_and_rational_prefix)
open Filter Topology
open scoped BigOperators

private theorem capitelliSommaWinProb_agrees (S : Finset ℕ) (n : ℕ) :
    capitelliSommaWinProb S n = winProb S n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have moves : capitelliSommaLegalMoves S n = legalMoves S n := rfl
    rw [capitelliSommaWinProb, winProb_eq, moves]
    split_ifs
    · have sameSum :
          (∑ s ∈ (legalMoves S n).attach, capitelliSommaWinProb S (n - s.1)) =
            ∑ s ∈ (legalMoves S n).attach, winProb S (n - s.1) := by
        exact Finset.sum_congr rfl fun s _ => ih _ (by
          have hs := (Finset.mem_filter.mp s.2).2
          omega)
      rw [sameSum, Finset.sum_attach (legalMoves S n) (fun s => winProb S (n - s))]
    · rfl

/-- Each move's window starts sliding when that move becomes legal. -/
private theorem capitelliSommaWindow_eq (S : Finset ℕ) (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    (∑ s ∈ S, ∑ r ∈ Finset.range s, b S (n + 1 - s + r)) =
      ∑ s ∈ S, ∑ r ∈ Finset.range s, b S (n - s + r) := by
  have slide (s : ℕ) :
      (∑ r ∈ Finset.range s, b S (n + 1 - s + r)) -
        (∑ r ∈ Finset.range s, b S (n - s + r)) =
          if 0 < s ∧ s ≤ n then b S n - b S (n - s) else 0 := by
    split_ifs with hs
    · exact window_step (b S) hs.2
    · by_cases hzero : s = 0
      · simp [hzero]
      · have hlt : n < s := lt_of_not_ge (fun hle => hs ⟨Nat.pos_of_ne_zero hzero, hle⟩)
        rw [show n + 1 - s = 0 by omega, show n - s = 0 by omega, sub_self]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [slide]
  rw [← Finset.sum_filter, ← legalMoves]
  by_cases h : (legalMoves S n).Nonempty
  · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, b_recurrence hOdd h, sub_self]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

private theorem capitelliSommaWindow_eq_prefix (S : Finset ℕ) (hOdd : ∀ s ∈ S, Odd s) (n : ℕ) :
    (∑ s ∈ S, ∑ r ∈ Finset.range s, b S (n - s + r)) =
      ∑ s ∈ S, ∑ r ∈ Finset.range s, b S r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [capitelliSommaWindow_eq S hOdd n, ih]

private theorem capitelliSommaAlphaOne_eq (S : Finset ℕ) (hOdd : ∀ s ∈ S, Odd s) :
    capitelliSommaAlphaOne S = -signedPrefixMean S / 2 := by
  have centered (r : ℕ) :
      (-1 : ℝ) ^ r * (capitelliSommaWinProb S r - 1 / 2) = b S r * (-(1 / 2)) := by
    rw [capitelliSommaWinProb_agrees]
    unfold b
    ring
  simp only [capitelliSommaAlphaOne, signedPrefixMean, centered]
  simp_rw [← Finset.sum_mul]
  rw [capitelliSommaWindow_eq_prefix S hOdd]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  intro S hS hOdd hgcd hZero
  have hMean : signedPrefixMean S = 0 := by
    rw [capitelliSommaAlphaOne_eq S hOdd] at hZero
    linarith
  obtain ⟨⟨hEven, hOddLimit⟩, _⟩ := parityLimits_and_rational_prefix hOdd hgcd
  rw [hMean, sub_zero] at hEven
  rw [hMean, add_zero] at hOddLimit
  apply result S hS hOdd hgcd
  refine ⟨(1 / 2 : ℝ), Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N₀, h₀⟩ := Metric.tendsto_atTop.1 hEven ε hε
  obtain ⟨N₁, h₁⟩ := Metric.tendsto_atTop.1 hOddLimit ε hε
  refine ⟨2 * max N₀ N₁, fun n hn => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact h₀ k (by omega)
  · exact h₁ k (by omega)
