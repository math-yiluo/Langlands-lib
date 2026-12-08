# The first-order identity for the Jacquet functional

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). It combines the first-order formula
(`KPComplexJacquetFirstOrder`), integration by parts (`KPComplexJacquetIntegrationByParts`) and
the divergence of the vector field (`KPComplexJacquetDivergence`).

## Derivatives of the open-cell picture

- `matrix_eq_sum_re_im`: a complex matrix is the real combination of the matrix units `E_{ab}`
  and `i E_{ab}`.
- `fderiv_nPic_eq_sum`: for smooth `f`, the derivative of `nPic f` at `x` along a constant `v` is
  `∑_{a,b} (Re Y_{ab} · nPic (R(E_{ab}) f) x + Im Y_{ab} · nPic (R(i E_{ab}) f) x)` with
  `Y = n(x)⁻¹ matOf v`. Indeed `D(nPic f)(x)[v] = R(Y) f (w₀ n(x))`.
- `nInvMat_mul_matOf_mem`: the entries of `n(x)⁻¹ matOf v` are polynomials of weight at most `r`.
- `integrable_mul_fderiv_nPic`: for `F` in the principal series, a polynomial `g` of weight
  at most `W` and a constant direction `v`, `g · D(nPic F)[v]` is integrable when
  `IsDeep ((W + r)/2) s`. This uses `fderiv_nPic_eq_sum`, the stability of the principal
  series under right derivatives, and `integrable_mul_nPic` (the entries of `n(x)⁻¹ matOf v`
  add weight at most `r`).
- `integrable_mul_fderiv_nPic_field`: along a polynomial vector field `y` whose components
  `x ↦ y x p` all have weight at most `W₂`, the function `f · D(nPic F)[y]` (with `f` of weight
  at most `W`) is integrable when `IsDeep ((W + W₂ + r)/2) s`. The proof expands `y` in the real
  basis `basisVec p`, `i · basisVec p` and applies the constant-direction lemma to the
  polynomials `Re (y p) · f`, `Im (y p) · f` of weight at most `W + W₂`. The constant-direction
  depth `(W + r)/2` alone does not suffice for a general field: for `r = 2`, `k = 0`,
  `s = (2, 0)` and the spherical section, `nPic` is `(1 + |z|²)^(-3)`, and its derivative along
  `y(z) = z |z|⁶` tends to `-6`, which is not integrable.

## The multiplier

`qMul k s X x = charDeriv k s (upperMat X x) - divR (vField X) x - phaseRate (vField X x)`.

- `conjMat_entry_mem`, `charDeriv_upperMat_mem`, `divTerm_mem`, `phaseRate_vField_mem`: if
  `constMat X` is `IsWMat δ`, the three terms are polynomials in `x` of weight at most `δ`, `δ`
  and `1 + δ`. The diagonal entries of `n X n⁻¹` have weight at most `δ`, and the adjacent
  coordinates of the field at most `1 + δ`.
- `qMul_mem`: `qMul k s X` has weight at most `1 + δ`.

## The identity

`jac_mul_nPic_rightDerivative`: let `constMat X` be `IsWMat δ`, `F` in the principal series of
`kpComplexCharacterFamily k s`, and `f` a polynomial of weight at most `W`. If
`IsDeep ((W + 2(n+1) + δ)/2) s`, then

`jac (f · nPic (R(X) F)) = jac ((qMul k s X · f - Df[vField X]) · nPic F)`.

Proof: by `nPic_rightDerivative`, `nPic (R(X) F) = charDeriv k s (upperMat X) · nPic F +
D(nPic F)[vField X]`. Integration by parts along the vector field (`jac_mul_fderiv_field`, with
the weight bounds of `vField_mem_wS_crude` and the integrability lemmas above) turns the second
term into `-jac ((Df[vField X] + f · divR (vField X) + phaseRate (vField X) · f) · nPic F)`.
`IsDeep.mono` adjusts the depth hypotheses.
