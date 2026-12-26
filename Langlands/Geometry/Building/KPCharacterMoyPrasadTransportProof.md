# Transport of the geometric-character Moy–Prasad groups: proof

`Langlands.Geometry.Building.characterMoyPrasadTransport` proves
`CharacterMoyPrasadTransportStatement` from `KPCharacterMoyPrasadTransport`.
The other imports in `Langlands.Geometry.Building` are
`KPCharacterMoyPrasadDescentProof` (for `comap_characterMoyPrasad_eq` and
`map_characterMoyPrasad_comparison`) and `ChamberIwahoriProof` (for
`ParahoricBuildingData.hasOppositeFactorPairs`); the root reflection data come
from `Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives`.

Let `P` and `P'` be parahoric building data of `G` over a nonarchimedean local
field `F`, both satisfying `SatisfiesApartmentAxioms`, and let `θ` be an
automorphism of `G`. Write `K` for the maximal unramified extension and `ι` for
the map `G(F) → G(K)`.

## The admissible map

`ValuationBuildingData.exists_transfer_of_isIso` gives `d ∈ G(F)`, an isomorphism
`s : S → S'` of the split tori with `i ≫ θ ≫ Int(d) = s ≫ i'`, and a transfer `t`
of the standard apartments along `φ = θ ≫ Int(d)` whose linear part is induced by
`s`. Then `isAdmissibleMap_transport` shows that `y ↦ d⁻¹ · t(y)` is
`θ`-admissible, where `t(y)` is `t.reducedBuildingEquiv y`. Uniqueness is
`eq_transport_of_isAdmissibleMap`. It needs relative root reflection data for
the split torus of `P'`; these are `RelativeRootReflectionData.ofOppositeFactorPairs`
applied to `P'.hasOppositeFactorPairs`, with `G` smooth because it is connected
reductive. This is the argument of `admissibleIsomorphism` (KP Lemma 14.0.5)
for two arbitrary parahoric building data. Every admissible map equals the
transported map, so it is bijective: a translation composed with the bijection
`t.reducedBuildingEquiv`.

## Lifted points

The private lemma `transferLiftedPoint` generalizes the proof of
`moyPrasadUnramifiedLiftTransport` in `KPMoyPrasadUnramifiedLiftTransportProof`
from one datum to two. The data are `φ`, `s`, an affine isomorphism `a₀` of the
standard apartments and a bijection `Φ₀` of reduced buildings, with
`Φ₀(g·z) = φ(g)·Φ₀(z)` and `Φ₀(A(x)) = A'(a₀ x)`. Let `L` and `L'` be compatible
special apartment lifts for `P` and `P'`, with buildings `C` and `C'` over `K`.
The lemma shows that the scalar extension `φ_K` of `φ` carries the lift `L.e x`
to `L'.e (a₀ x)`. In the sense of
`MaximalUnramified.BuildingData.AutomorphismMapsPoint`: there are `g ∈ G(K)` and
an isomorphism of the upstairs split tori such that the comparison `U` of `C` and
`C'` along `φ_K ≫ Int(g)` sends the point of `L.e x` to `g` times the point of
`L'.e (a₀ x)`.

The element `g` comes from conjugacy of maximal split tori over `K`. Let
`W(z) = g⁻¹ · U(z)` and `E = W ∘ L.buildingMap ∘ Φ₀⁻¹` from the reduced building
of `P'` to that of `C'`. Then:

1. `E(k·z) = ι(k)·E(z)`, from the equivariance of `Φ₀`, `L.buildingMap` and `U`.
2. On the standard apartment of `P'`, `E` is `g⁻¹` times an affine chart: the
   comparison of apartments, composed with the affine lift (`exists_affineLift`)
   and `a₀⁻¹`.
3. `E` maps the standard apartment of `P'` into the image of `L'.buildingMap`.
   The point `W(L.e y)` is fixed by `Gal(K/F)` (`buildingComparison_galoisFixed`,
   via the transport of Galois-fixed valuation families). It is also fixed by the
   unramified units of the split torus of `P'`
   (`fixedByUnramifiedTorusUnits_of_equivariant`, using `s`). KP Proposition
   9.3.13 for the lift (`exists_eq_apartmentMap_e`) then places it in the
   apartment of `L'`.

Rigidity of the descended building (`eq_buildingMap_of_affine_chart`, through
`referenceApartmentDescent`, with the building axiom of `P'` from
`chapterSevenBuildingAxioms`) gives `E = L'.buildingMap`. At `A'(a₀ x)` this says
`W(L.e x) = L'.e (a₀ x)`.

## The groups

`map_moyPrasad_of_automorphismMapsPoint` turns this into an equality of upstairs
groups:

`φ_K(C.moyPrasad (L.e x) r) = C'.moyPrasad (L'.e (a₀ x)) r`.

First `map_characterMoyPrasad_comparison` transports along `φ_K ≫ Int(g)`; then
the conjugation clause of `MaximalUnramified.localMoyPrasadGroupProperties`
cancels `g`. Both lifts are taken to be the chosen ones,
`P.unramifiedApartmentLift` and `P'.unramifiedApartmentLift`. The descent
equality `comap_characterMoyPrasad_eq` identifies `ι⁻¹` of each side with
`characterMoyPrasad` at `A(x)` and at `A'(a₀ x)`. Taking the inverse image under
`ι` commutes with the transport because `ι ∘ φ = φ_K ∘ ι` (`rationalExtend_map`)
and both maps are bijective (`map_comap_rationalExtend`). Hence

`φ(P.characterMoyPrasad hP (A x) r) = P'.characterMoyPrasad hP' (A'(a₀ x)) r`.

For a general point `y = g·A(x)`, `characterMoyPrasad_smul` on both sides and
`φ ∘ Int(g) = Int(φ g) ∘ φ` give `φ(P.characterMoyPrasad hP y r) =
P'.characterMoyPrasad hP' (Φ₀ y) r` (`map_characterMoyPrasad_transfer`). Apply
this to `Φ₀ = t.reducedBuildingEquiv`, `a₀ = t.e` and `φ = θ ≫ Int(d)`. On points
`θ = Int(d⁻¹) ∘ φ`, and `characterMoyPrasad_smul` for `d⁻¹` then gives the
equality at `d⁻¹·t(y)`. The strict groups follow by taking images of the
supremum over depths `s > r` (`Subgroup.map_iSup`).

Sources: Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Definition 14.0.1
and Lemma 14.0.5 (p. 491) for admissible maps, Proposition 9.3.13 for the fixed
points of the unramified building, and §13.2 (pp. 468–469) for the filtration;
Moy–Prasad, *Jacquet functors and unrefined minimal K-types*, §3.2,
pp. 102–103.
