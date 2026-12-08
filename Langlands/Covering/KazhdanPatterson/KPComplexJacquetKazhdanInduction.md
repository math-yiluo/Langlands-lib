# Reaching every polynomial weight by induction on the weight

An abstract induction used in the proof of `KPComplexJacquetContinuationSeminormBoundStatement`
(module `KPComplexJacquetContinuationSeminormBound`), where it shows that every polynomial weight
in the Jacquet integral can be traded for right derivatives (module
`KPComplexJacquetPolynomialWeights`). The argument is internal to that proof.

## The data

`KazhdanData r S` packages, for a parameter type `S`:

- a class `R` of families `S → PolyFun r` of polynomial functions on the coordinates of the upper
  unipotent group, containing `0` and `1` and closed under sums and under multiplication by the
  admissible coefficients `Good : (S → ℂ) → Prop` (which contain the constants);
- for each flag `ε : Bool` and parameter `s`, a matrix of functions `Q ε s` with `IsWMat 1`,
  scalars `μ ε a s` (admissible in `s`) and a nonzero constant `c ε`, related to the coordinate
  matrix `nHat ε` row by row: for `a = a' + 1`,
  `∑_k nHat ε a k · Q ε s k b = μ ε a s · nHat ε a b + c ε · nHat ε a' b`
  (the field `row`);
- correction operators `D ε b k` raising the weight by at most `b - k` (`D_mem`);
- the step (`step`): if the constant family `m` lies in `R` and `m` is polynomial, then
  `s ↦ Q ε s k b · m - D ε b k m` lies in `R`.

`KazhdanData.sum_mem`, `const_smul_mem` and `sub_mem` are the derived closure properties.

## The induction

`ReachesWeight W` says that every `m ∈ wS r W` gives a constant family `fun _ => m` of `R`;
it holds for `W < 0` (`reachesWeight_of_neg`, since then `m = 0`).

`inner`: assume `ReachesWeight (W - 1)`. Then for `a' < b'` and `m ∈ wS r (W - (b' - a'))`, the
family `nHat ε a' b' · m` lies in `R`. The proof is by descending induction on the column `b'`.
With `a = a' + 1`, the row identity multiplied by `m` gives

`c ε · nHat ε a' b' · m = ∑_k nHat ε a k · (Q ε s k b' · m) - μ ε a s · nHat ε a b' · m`.

The last term has weight at most `W - 1` and is in `R` by hypothesis. In the sum, only
`a ≤ k ≤ b' + 1` contribute (`nHat` is upper triangular and `Q` is `IsWMat 1`). For such `k` put
`m_k = nHat ε a k · m`, of weight at most `W - (b' + 1 - k)`. It is in `R`: by hypothesis if
`k ≤ b'`, and by the induction on the column (column `b' + 1 > b'`, row `a < k`) if
`k = b' + 1`. The step gives `Q ε s k b' · m_k - D ε b' k m_k ∈ R`, and `D ε b' k m_k` has weight
at most `W - 1`, so `Q ε s k b' · m_k ∈ R`. Dividing by `c ε ≠ 0` concludes.

`reachesWeight`: `ReachesWeight W` for all `W : ℕ`, by induction on `W`. A monomial of weight at
most `W` is `1` or `nHat ε a' b' · m` with `m` a monomial of weight at most `W - (b' - a')`, which
`inner` covers; the span is handled by the closure properties.

`mem_of_mem_polySpace`: every polynomial function gives a constant family of `R`.
