# Weights and `𝔰𝔩_2`-triples

`Langlands/Representation/Archimedean/GLPRVLowestWeights.lean` proves that, under local
nilpotence of the root vectors, the weights of a module over `U(𝔤𝔩_n(ℂ))` are stable under
permutations of the coordinates.

## Results

- `IsWt.pow_eU_smul`: `E_ab^t` shifts weights by `t (ε_a - ε_b)`.
- `sl2_hxy`, `sl2_hhy`: for `a ≠ b`, `(E_ab, E_ba, E_aa - E_bb)` is an `𝔰𝔩_2`-triple.
- `exists_isWt_swap`: suppose `E_ab` and `E_ba` act locally nilpotently and `v ≠ 0` has weight
  `μ` with `μ_a - μ_b = m ∈ ℕ`. Then some nonzero vector has weight `μ ∘ (a b)`.
- `exists_isWt_perm`: suppose the adjacent root vectors `E_{i,i+1}`, `E_{i+1,i}` act locally
  nilpotently. Then for every permutation `σ` and every nonzero weight vector of weight `μ` with
  integral differences (`IntDiff μ`), some nonzero vector has weight `μ ∘ σ`.

## Proof

For `exists_isWt_swap`, let `u = E_ab^r v ≠ 0` with `E_ab u = 0`, the top of the `E_ab`-string
through `v`. Then `u` is primitive of weight `m + 2r` for `E_aa - E_bb`. By `primitive_string`,
`E_ba^(m+r) u ≠ 0`, and its weight is `μ ∘ (a b)`.

For the case `μ_b - μ_a ∈ ℕ`, exchange `a` and `b`. Permutations are products of adjacent
transpositions, which gives `exists_isWt_perm` by induction.

## Source

This is the `𝒲`-invariance of weights of finite-dimensional modules, J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in Mathematics 9, Springer, §21.2, Theorem
(p. 113). The argument with `𝔰𝔩_2`-strings is the one given there.
