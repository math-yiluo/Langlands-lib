# Integrability of products of local functions on adelic vectors

This module proves a Fubini-type integrability criterion on `𝔸_F^ι`, for a number field `F` and a finite type `ι`. It is the measure-theoretic input of the adelic Gindikin–Karpelevich convergence in `Langlands.Global.AdelicGindikinKarpelevich`.

## Coordinates

- `realCoordinates v x : ι → ℝ` and `complexCoordinates w x : ι → ℂ` are the coordinates of an adelic vector `x` at a real place `v` and at a complex place `w`. They are read through the mixed-space equivalence `ringEquiv_mixedSpace`.
- `AdelicCoordinateExhaustion.component v x : ι → F_v` gives the coordinates at a finite place `v`, through `finiteProjection`.
- `AdelicCoordinateExhaustion.integralOutside ι S` is the set of vectors whose entries lie in `𝒪_v` at every finite place `v ∉ S`. `AdelicCoordinateExhaustion.measurableSet_integralOutside` shows that it is Borel measurable.

## Main result

`integrableOn_prod_local`: let `μ` be an additive Haar measure on `𝔸_F` (Borel σ-algebra), and let `μR v`, `μC w`, `ν v` be Haar measures on `ℝ`, `ℂ` and `F_v`. Take local functions `hR v : ℝ^ι → ℂ`, `hC w : ℂ^ι → ℂ` and `hS v : F_v^ι → ℂ` (`v ∈ S`), each integrable for the product of copies of the corresponding local Haar measure. Then

`x ↦ ∏_v hR v (x_v) · ∏_w hC w (x_w) · ∏_(v ∈ S) hS v (x_v)`

is integrable for `μ^ι` on `AdelicCoordinateExhaustion.integralOutside ι S`.

## Proof

- `rowEquiv` identifies `𝔸_F^ι` with the row matrices `M_(1,|ι|)(𝔸_F)`.
- `vectorTheta` composes `rowEquiv` with the coordinate map `RankinSelbergGlobal.RectangleTate.theta` of adelic rectangular matrices. That map sends a matrix to its archimedean components, its components at the places of `S`, and its component in the restricted product off `S`. `vectorTheta_real`, `vectorTheta_complex` and `vectorTheta_local` compute the components. `mem_integralOutside_iff` shows that integrality outside `S` means the off-`S` component lies in `offSet F S 1 |ι|`.
- `integrable_row` transports the integrability of the local functions to row matrices, through the identification of `β^(1 × |ι|)` with `β^ι` by `Fintype.equivFin ι`.
- `integrable_tensor` shows that `tensor hR hC hS` is integrable for `RankinSelbergGlobal.RectangleTate.productMeasure`. This is the product of the local functions with the indicator of `offSet`, which has finite measure. The proof is Fubini's theorem for the product measure.
- By uniqueness of Haar measure, the image of `μ^ι` under `vectorTheta` is a constant multiple of that product measure. Hence the pulled-back function is integrable for `μ^ι`. On `AdelicCoordinateExhaustion.integralOutside ι S` it agrees with the stated product.
