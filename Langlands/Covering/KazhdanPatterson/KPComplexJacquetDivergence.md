# The vector field of the first-order formula and its divergence

Part of the proof of `KPComplexJacquetContinuationSeminormBoundStatement` (module
`KPComplexJacquetContinuationSeminormBound`). The first-order formula `nPic_rightDerivative` of
`KPComplexJacquetFirstOrder` involves the vector field `vField X x = coordsOf (vMat X x)`, with
`vMat X x = suPart(n X n⁻¹) · n` and `n = unipMat x`. This module shows that the components of the
field are polynomials of controlled weight and computes its real divergence, for the integration
by parts of `KPComplexJacquetIntegrationByParts`.

## Polynomiality and weights

- `conjHat X = nHat false · constMat X · nInv false` and `vHat X = suPartHat (conjHat X) · nHat false`
  are the corresponding matrices of polynomial functions; `evalMat_conjHat` and `evalMat_vHat`
  evaluate them to `conjMat X x` and `vMat X x`.
- `isWMat_conjHat`, `isWMat_vHat`: if `constMat X` is `IsWMat δ`, so are `conjHat X` and `vHat X`.
  `isWMat_constMat_of_le`: every constant matrix is `IsWMat δ` for `r ≤ δ + 1`;
  `isWMat_constMat_single`: the matrix unit `E_{bk}` is `IsWMat (b - k)`.
- `vField_mem_wS`: the component of `vField X` at the coordinate `p` lies in
  `wS r (coordHt p + δ)`.

## Holomorphy

`HolEntries A` says that every entry of `x ↦ A x` is complex differentiable. It is closed under
sums, products, constants, powers and finite sums. `holEntries_unipMat`, `holEntries_nInvMat`,
`holEntries_conjMat` and `holEntries_vMat` give holomorphy of the matrices above, and
`differentiable_vField` that of the field.

## The divergence

For `c < d`, `xi c d x = coordsOf (E_{cd} · n(x))` is the infinitesimal left translation by the
matrix unit. `unipMat_add_smul_xi`, `nInvMat_add_smul_xi` and `conjMat_add_smul_xi` show that
moving `x` along `xi c d x` multiplies `n(x)` on the left by `1 + t E_{cd}`, and conjugates
`n X n⁻¹` by it. Hence (`fderiv_conjMat_xi`) the derivative of the entry `(c, d)` of `n X n⁻¹`
along `xi c d x` is `M_dd - M_cc`, where `M = conjMat X x`.

- `holDiv y x = ∑_p ∂_{x_p} y_p(x)` is the holomorphic divergence, and
  `divTerm X x = ∑_{c<d} (M_dd - M_cc)`.
- `holDiv_vField`: `holDiv (vField X) x = divTerm X x`. The field is `∑_{c<d} M_cd(x) · xi c d x`,
  and the coordinate `(c, k)` of `xi c d x` is `n(x)_{dk}`, which does not depend on `x_{ck}`
  (as `c ≠ d`); so `xi c d` has divergence `0`, and the divergence of the field is
  `∑_{c<d} D M_cd(x)[xi c d x] = divTerm X x`. The proof computes the derivative of each
  coordinate of the field along its own direction and exchanges the sums explicitly.
- `divR_eq_two_re_holDiv`: for a holomorphic field the real divergence `divR` is twice the real
  part of the holomorphic one (Cauchy–Riemann).
- `divR_vField`: `divR (vField X) x = 2 Re(divTerm X x)`.
