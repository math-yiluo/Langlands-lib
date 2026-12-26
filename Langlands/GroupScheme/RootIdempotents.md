# Eigen-idempotents of an element of order dividing `m`

Module `Langlands.GroupScheme.RootIdempotents`.

Let `K` be a field, `m ≠ 0` a natural number with `(m : K) ≠ 0`, and `ζ ∈ K` a
primitive `m`-th root of unity. Let `A` be a commutative `K`-algebra and `v ∈ A` with
`v ^ m = 1`. Then `A` splits as the product of the eigenspaces of multiplication by
`v`, with eigenvalues `ζ ^ i` for `i ∈ ℤ/m`. This is the discrete Fourier transform on
`ℤ/m`. The module writes down the projections

`e_i(v) = (1/m) Σ_{n ∈ ℤ/m} ζ^{-i n} v^n`  (`idem ζ v i`)

and proves that they form a complete orthogonal family of idempotents of `A`, with
`v e_i = ζ^i e_i`. This is the standard decomposition of a representation of the
cyclic group `ℤ/m` over a field containing the `m`-th roots of unity, written out in
an arbitrary commutative algebra.

## Results

Exponents are taken through `ZMod.val`, so that `n ∈ ℤ/m` gives `v ^ n.val`.

- `pow_val_add`, `pow_val_zero`, `pow_val_one`, `pow_val_nsmul`: for `x ^ m = 1` in
  a monoid, `n ↦ x ^ n.val` is a homomorphism from `ℤ/m`. These are proved from
  `ZMod.val_add` and `pow_mul` with `x ^ m = 1`.
- `rootChar ζ i = ζ ^ i.val`, the character of `ℤ/m` attached to `ζ`, with
  `rootChar_add`, `rootChar_zero`, `rootChar_nsmul`, `rootChar_neg_mul` and
  `rootChar_ne_zero`. For primitive `ζ`: `rootChar_ne_one` (`rootChar ζ a ≠ 1` for
  `a ≠ 0`) and `rootChar_injective`.
- `sum_rootChar_mul`: orthogonality, `Σ_n ζ^{a n} = m` if `a = 0` and `0` otherwise.
  For `a ≠ 0`, shifting the index by `1` multiplies the sum by `ζ^a ≠ 1`, so the sum
  vanishes.
- `idem ζ v i`: the element `e_i(v)` above.
- `mul_idem`: `v e_i = ζ^i e_i`. Multiplying by `v` shifts the index of the sum by `1`,
  which is a reindexing of `ℤ/m`. `pow_mul_idem` gives `v^n e_i = ζ^{i n} e_i`.
- `sum_idem`: `Σ_i e_i = 1`. Exchange the two sums and apply orthogonality to the
  inner sum; only the term `n = 0`, namely `m · v^0`, survives.
- `idem_mul_idem`: `e_i e_j` is `e_j` if `i = j` and `0` otherwise. Expand `e_i`,
  use `v^n e_j = ζ^{j n} e_j`, and apply orthogonality to `Σ_n ζ^{(j - i) n}`.
  Consequences: `idem_mul_self`, `isIdempotentElem_idem`, and
  `completeOrthogonalIdempotents_idem`, which says that the `e_i` form a complete
  orthogonal family (Mathlib's `CompleteOrthogonalIdempotents`).
- `idem_mul_of_mul_eq`: if `v e = ζ^r e`, then `e_r e = e` and `e_i e = 0` for
  `i ≠ r`. For `i ≠ r`, `e_i e` is an eigenvector of `v` for both `ζ^i` and `ζ^r`,
  which differ by `rootChar_injective`, so it is zero. Then `e = Σ_i e_i e = e_r e`.
- `idem_algebraMap`: for a scalar `v = ζ^r` (the image of `rootChar ζ r` in `A`),
  `e_i(v)` is `1` if `i = r` and `0` otherwise. This is the previous result with
  `e = 1`.
- `map_idem`: let `f : A → A'` be a ring map that is semilinear over a field
  endomorphism `σ` of `K` with `σ ζ = ζ^t`. Then `f(e_i(v)) = e_{t i}(f v)`. Apply `f`
  termwise and compute `σ(ζ^{-i n}) = ζ^{-t i n}`. With `σ` the Frobenius `x ↦ x^q` of
  a finite field, `t = q`, this describes how the Frobenius permutes the
  eigen-idempotents.
