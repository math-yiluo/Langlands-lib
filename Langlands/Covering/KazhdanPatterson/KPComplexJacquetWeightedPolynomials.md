# Weighted polynomial functions in complex coordinates

This module provides the polynomial bookkeeping used in the proof of
`KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). It is internal to that proof: the definitions are
elementary and are not taken from the literature.

Fix a finite index type `ι` and a height `ht : ι → ℕ`. The functions considered are functions
`(ι → ℂ) → ℂ`, namespace `Langlands.KazhdanPatterson.WeightedPolynomial`.

## Monomials and the weight filtration

- `coordFun (e, ε)` is the coordinate function `x ↦ x e`, or its conjugate `x ↦ conj (x e)` when
  the flag `ε` is `true`.
- `monoFun l` is the product of the coordinate functions of a list `l` of indices with flags, and
  `monoWeight ht l` is the sum of the heights of its indices.
- `weightSpace ht W` (for `W : ℤ`) is the complex span of the monomials of weight at most `W`;
  `polySpace ht` is the union of the `weightSpace ht W` for `W : ℕ`, i.e. all polynomial
  functions in the coordinates and their conjugates.

The basic closure properties are:

- `weightSpace_mono`: the spaces increase with `W`; `one_mem_weightSpace`, `const_mem_weightSpace`
  and `coordFun_mem` place the constants (for `W ≥ 0`) and the coordinates (for `W` at least the
  height).
- `eq_zero_of_mem_weightSpace`: for `W < 0` the space is `0`.
- `mul_mem_weightSpace`: products add weights; `pow_mem_weightSpace`: `f ^ n` has weight `n W`.
- `mem_polySpace_of_mem` and `exists_weight_of_mem_polySpace` pass between `polySpace` and the
  weight spaces.
- `conj_mem_weightSpace`: complex conjugation preserves each weight space.

## Derivatives along vector fields

`differentiable_of_mem_weightSpace` and `differentiable_of_mem_polySpace`: polynomial functions are
real differentiable. `fieldDeriv V f x = Df(x)[V x]` is the derivative of `f` along a vector field
`V : (ι → ℂ) → (ι → ℂ)`; it is additive, `ℂ`-linear and satisfies the Leibniz rule
(`fieldDeriv_add`, `fieldDeriv_smul`, `fieldDeriv_mul`).

`fieldDeriv_mem_weightSpace`: if every component `x ↦ V x e` lies in `weightSpace ht (ht e + δ)`,
then the derivative along `V` maps `weightSpace ht W` into `weightSpace ht (W + δ)`. The proof
is by induction on the span, using the Leibniz rule on monomials: differentiating the factor
`x e` (or its conjugate) replaces it by `V x e` (or its conjugate), which changes the weight by
at most `δ`.
