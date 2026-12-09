import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Topology.Instances.Real.Lemmas

open scoped BigOperators

/-- Legal moves from a pile of size `n`. -/
def capitelliSommaLegalMoves (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  S.filter fun s => 0 < s ∧ s ≤ n

/-- The next player's winning probability under uniform choice among legal moves. -/
noncomputable def capitelliSommaWinProb (S : Finset ℕ) (n : ℕ) : ℝ :=
  if h : (capitelliSommaLegalMoves S n).Nonempty then
    1 - (∑ s ∈ (capitelliSommaLegalMoves S n).attach,
      capitelliSommaWinProb S (n - s.1)) / (capitelliSommaLegalMoves S n).card
  else 0
termination_by n
decreasing_by
  have hs := (Finset.mem_filter.mp s.2).2
  omega

/-- The coefficient of the simple root `-1`, obtained by applying the coefficients of
`χ_S(X)/(X+1)` to the centered initial values and normalizing by `χ_S'(-1)`.
For odd moves and `M = max S`, each move `s` contributes weight `(-1)^i`
to the indices `M - s ≤ i < M`. -/
noncomputable def capitelliSommaAlphaOne (S : Finset ℕ) : ℝ :=
  let M := S.sup id
  (∑ s ∈ S, ∑ r ∈ Finset.range s,
    (-1 : ℝ) ^ (M - s + r) * (capitelliSommaWinProb S (M - s + r) - 1 / 2)) /
    (∑ s ∈ S, (s : ℝ))

/-- Capitelli–Somma, arXiv:2405.19593v1, Question 3.4 in the all-odd case of §3. -/
def wishpool_target_prop : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → (∀ s ∈ S, Odd s) → S.gcd id = 1 →
    capitelliSommaAlphaOne S ≠ 0
