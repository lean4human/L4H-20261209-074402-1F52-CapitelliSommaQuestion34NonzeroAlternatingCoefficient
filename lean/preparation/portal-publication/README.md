# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonvanishing of the alternating coefficient in all-odd randomized subtraction games (Capitelli–Somma Question 3.4)

## Original statement

    Let $S$ be a finite nonempty set of positive odd integers with $\gcd S=1$, and let $M=\max S$. At pile size $n$, choose uniformly from the legal subtractions $A_n=\{s\in S:s\le n\}$. The player with no legal move loses. The next player's winning probability $a_n^S$ is zero when $A_n$ is empty and otherwise satisfies $a_n^S=1-|A_n|^{-1}\sum_{s\in A_n}a_{n-s}^S$.
    
    The characteristic polynomial of the centered recurrence is $\chi_S(X)=|S|X^M+\sum_{s\in S}X^{M-s}$. Let $\alpha_1$ be the coefficient of the simple root $-1$ in the recurrence expansion of $a_n^S-\tfrac12$. Equivalently, apply the coefficients of $\chi_S(X)/(X+1)$ to the centered initial values and divide by $\chi_S'(-1)$:
    $$
    \alpha_1=\frac{\sum_{s\in S}\sum_{i=M-s}^{M-1}(-1)^i(a_i^S-\tfrac12)}{\sum_{s\in S}s}.
    $$
    Is $\alpha_1\ne0$ for every such $S$?

## Source or original work

    Nicolás Capitelli and Francisco Somma, On sequences arising from randomizing subtraction games, arXiv:2405.19593v1 (30 May 2024). Question 3.4, §3, printed and PDF p. 9. The all-odd context is on pp. 7–8. Equations (2)–(5) define the recurrence and coefficient on pp. 2–3.

## Definitions and assumptions

    $S\subset\mathbb{Z}_{>0}$ is finite and nonempty, every move in $S$ is odd, and $\gcd S=1$. At every position the current player chooses uniformly among legal moves and loses if no move is available.
