# Apartment independence of the minimal congruent Moy–Prasad groups

Module `Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadApartmentIndependenceProof`.

## Main theorem

`minimalCongruentMoyPrasadApartmentIndependence :
MinimalCongruentMoyPrasadApartmentIndependenceStatement.{u}`, in namespace
`Langlands.Geometry.Building`, at an arbitrary universe `u`.

The statement (module `KPMinimalCongruentCentralizerStatements`) is the following.
`F` is a nonarchimedean local field and `K = UnramifiedClosure F`. Let `B` and `B'` be
building data over `K` for the same group `H`, with torus centralizers (`hT`, `hT'`), and
let `x ∈ A(S)` and `x' ∈ A(S')` satisfy `B.IsSameBuildingPoint B' x x'`: for some
`g ∈ H(K)` and `e : B.S ≅ B'.S` with
`he : B.i ≫ (H.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ B'.i`, the comparison
`B.buildingComparison B' e (H.innerIso g) he` sends `[x]` to `g · [x']`. Then
`G(K)ᵐᶜ_{x,r} = G(K)ᵐᶜ_{x',r}` for every `r ≥ 0`.
This is the minimal congruent version of KP Propositions 7.3.17 and 7.6.4 (Kaletha–Prasad,
*Bruhat–Tits theory: a new approach*, 2023): the group attached to a point of the building
does not depend on the apartment used to present it.

## Proof

Write `f = H.innerIso g` and `y = B.apartmentComparison B' e f he x ∈ A(S')`.

1. `map_minimalCongruentMoyPrasad_comparison` (module
   `KPMinimalCongruentMoyPrasadTransport`) gives
   `f(G(K)ᵐᶜ_{x,r}) = G'(K)ᵐᶜ_{y,r}`. On `K`-points `f` is conjugation by `g`
   (`rationalPoints_map_innerIso`).
2. By `buildingComparison_apartmentMap`, the hypothesis reads `[y] = g · [x']` in the
   reduced building of `B'`, so `[x'] = g⁻¹ · [y]`.
3. Equivariance `minimalCongruentMoyPrasad_map_conj` (module
   `KPMinimalCongruentLocalProperties`) for `B'` and `g⁻¹` gives
   `g⁻¹ G'(K)ᵐᶜ_{y,r} g = G'(K)ᵐᶜ_{x',r}`.
4. Combining the two, `G'(K)ᵐᶜ_{x',r}` is the image of `G(K)ᵐᶜ_{x,r}` under conjugation by
   `g` followed by conjugation by `g⁻¹`, which is the identity.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
