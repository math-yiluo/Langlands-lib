# Factorization of the adelic Iwasawa weight over the places

For a number field `F` and `s ∈ ℝ^(m+1)`, the adelic Iwasawa weight `Langlands.Global.PrimitiveAdelicHeight.iwasawaWeight F (m + 1) s` sends `g = β κ` to `∏_i |β_(i i)|_𝔸 ^ s_i`. Here `β` is upper triangular and `κ` lies in the standard compact subgroup `standardCompact F (m + 1)`. This module writes the weight as a product of local weights when `g` is integral at the finite places outside a finite set `S`.

## Components

- `finiteComponent v g` is the component of `g ∈ GL_(m+1)(𝔸_F)` at a finite place `v`, the image under `finiteProjection`. It is multiplicative (`finiteComponent_mul`).
- `realPart v g` and `complexPart w g` are the components at a real place `v` and at a complex place `w`. They are `realComponent` and `complexComponent` of the infinite part.
- `IsIntegralOutside S g` says that `finiteComponent v g ∈ GL_(m+1)(𝒪_v)` (`integralGL v m` of `Langlands.Global.FiniteCompletionSphericalWeight`) for every finite place `v ∉ S`.

## The factorization

`iwasawaWeight_eq_prod`: if `IsIntegralOutside S g`, then

`iwasawaWeight F (m + 1) s g = ∏_(v real) φ_s(g_v) · ∏_(w complex) φ_(2s)(g_w) · ∏_(v ∈ S) finiteWeight v s (g_v)`.

Here `φ_e` is the archimedean spherical weight `SphericalWeight.sphericalWeight`, and `finiteWeight` is the weight of `Langlands.Global.FiniteCompletionSphericalWeight`.

## Proof

Fix an Iwasawa factorization `g = β κ`.

- The components of `κ` lie in the local maximal compact subgroups: `finiteComponent_mem_integralGL` at the finite places, and `realComponent_mem_unitaryCompact`, `complexComponent_mem_unitaryCompact` at the archimedean places. The components of `β` are upper triangular (`finiteComponent_isUpperTriangular`, `realPart_isUpperTriangular`, `complexPart_isUpperTriangular`).
- So each local weight is the product of the local norms of the diagonal entries of `β_v` raised to the powers `s_i`: `sphericalWeight_realPart`, `sphericalWeight_complexPart` (with the squared norm at a complex place, whence `2 s`) and `finiteWeight_finiteComponent`.
- At a finite place `v ∉ S`, `β_v = g_v κ_v⁻¹ ∈ GL_(m+1)(𝒪_v)`, so its diagonal entries have norm one (`norm_diag_eq_one`).
- The idele norm of each diagonal entry is the product of its local norms, which can be taken over the archimedean places and the places of `S`. `prod_rpow_regroup` regroups the product over `i` of powers of products over places as products over places.
