# Adelic Gindikin–Karpelevich convergence on the integral-outside-`S` coordinates

Let `F` be a number field and `w` a permutation of `Fin (m + 1)`. Take adelic coordinates `Y` indexed by the positions `permutationInversions (m + 1) w⁻¹`. This module proves that the adelic Iwasawa weight is integrable along `U ∩ w U⁻ w⁻¹` on the coordinates that are integral outside a finite set of finite places. This is a convergence statement of Gindikin–Karpelevich type.

## Definitions

- `inversionUnipotentElement w Y` is `n(Y)`, the upper unitriangular adelic matrix `borelMatrixUpperUnipotent (weylInversionMatrix w Y)`. It has the entries `Y` at the given positions and zeros elsewhere above the diagonal.
- `inversionElement w Y` is `P_w⁻¹ n(Y)`, with `P_w = permutation (m + 1) (Adeles F) w`.
- `inversionEquiv w` identifies the inversion roots of `w` (`InversionRoot w`, the pairs `i < j` with `w⁻¹ j < w⁻¹ i`) with the positions `permutationInversions (m + 1) w⁻¹`. These index the coordinates and the product measure. The convergence hypothesis below is imposed at the pairs reversed by `w` instead; the two sets agree when `w⁻¹ = w`.
- Auxiliary facts:
  - `borelMatrixUpperUnipotent_entry` gives the entries of `borelMatrixUpperUnipotent X`: `X i j` above the diagonal, `1` on it, `0` below.
  - `Langlands.Automorphic.map_permutation` shows that ring homomorphisms preserve permutation matrices.
  - `integrable_comp_reindex` shows that integrability for a product measure is preserved by reindexing the factors.

## Main result

`integrableOn_iwasawaWeight`: let `μ` be an additive Haar measure on `𝔸_F` and `S` a finite set of finite places. Assume `s_i − s_j > j − i` whenever `i < j` and `w j < w i`. Then `Y ↦ iwasawaWeight F (m + 1) s (P_w⁻¹ n(Y))` is integrable for `μ^(positions)` on `AdelicCoordinateExhaustion.integralOutside _ S`, the coordinates integral at every finite place outside `S`.

## Proof

- Local components. `map_inversionElement` computes the image of `P_w⁻¹ n(Y)` under a ring homomorphism. As a result, the real, complex and finite components of `inversionElement w Y` are the local elements `P_w⁻¹ n(Y_v)`, written with the inversion coordinates `inversionCoordinates` of `Langlands.GeneralLinear` (`realPart_inversionElement`, `complexPart_inversionElement`, `finiteComponent_inversionElement`).
- Integrality. If `Y ∈ AdelicCoordinateExhaustion.integralOutside _ S`, then `P_w⁻¹ n(Y)` is integral at the finite places outside `S` (`isIntegralOutside_inversionElement`). Permutation matrices lie in `GL_(m+1)(𝒪_v)` (`permutation_mem_integralGL`). An upper unitriangular matrix with integral entries has an integral inverse, since its determinant is one (`mem_integralGL_of_mem_upperUnipotent`).
- Factorization. On `AdelicCoordinateExhaustion.integralOutside _ S` the weight factors by `iwasawaWeight_eq_prod` (`Langlands.Global.IwasawaWeightPlaceFactorization`). The factors are the archimedean spherical weights `φ_s` (real places) and `φ_(2s)` (complex places), and the finite weights at the places of `S`, each evaluated at `P_w⁻¹ n(Y_v)`.
- Local integrability. Each local factor is integrable by the local convergence theorems. At the archimedean places this is `integrable_sphericalWeight` with `rootCondition_real` and `rootCondition_complex`. At the places of `S` it is `integrable_finiteWeight`. These are reindexed from `InversionRoot w` to the positions by `integrable_comp_reindex`.
- Assembly. `integrableOn_prod_local` (`Langlands.Global.AdelicVectorIntegrability`) gives the integrability of the product on `AdelicCoordinateExhaustion.integralOutside _ S`. Taking the real part recovers the real-valued weight.
