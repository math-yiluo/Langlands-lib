# Nearby stalks on the identity chart from the generic restriction

## Setting

`k` is a field and `e : FourierEnd` an end. `S = Spec (endRing k)` is the end
trait, `η = puncturedEnd k e` the punctured end trait and
`j = puncturedEndToTrait k e : η ⟶ S`. The identity chart of `S` is the chart
`f = 𝟙 S` over `ι = endStrictRingHom k`; for a complex `B` on `S`,
`chartNearbyCycles Λ ι (𝟙 S) B` is the nearby-cycles complex
`Ψ(B^nr) = ((traitNearbyModel ι (𝟙 S)).nearbyCycles Λ).obj (L(p)^* B)` on the
strict special fibre, where `p = strictChartProjection ι (𝟙 S)`, and
`nearbyCyclesAction Λ (𝟙 S) B` is its Galois action (`NearbyCyclesGaloisAction`).

The Library's generic stalk of a complex `C` on `η`, `endGenericStalk k ℓ e C`
(`LocalTameFourier`), is the stalk cohomology in degree `0` of the nearby cycles
of `j_! C` at the lift of the closed point, with the action
`endGenericStalkAction` induced by `rationalNearbyStalkAction`.

Nearby cycles on the identity chart depend only on the restriction of a complex
to `η`. This module proves the equivariant form needed when a complex `B` on `S`
restricts to a shift of `C`: for `c : j^* B ≅ C[1]`, the stalk cohomology in
degree `-1` of the nearby cycles of `B` is the generic stalk of `C`, with its
Galois action.

## Contents

Abstract category theory:

- `semilinear_shift_aux`: let `P : 𝒳 ⥤ 𝒢`, `Ψ : 𝒢 ⥤ 𝒮`, `G : 𝒢 ⥤ 𝒢` and
  `S : 𝒮 ⥤ 𝒮` commute with the shifts, and let `α : Ψ ⋙ S ⟶ G ⋙ Ψ` and
  `κ : P ≅ P ⋙ G` be compatible with the shifts. The maps
  `α_{P B} ≫ Ψ(κ⁻¹_B) : S(Ψ(P B)) ⟶ Ψ(P B)` for `B` and for `B[n]` are
  intertwined by the shift compatibility `e` of `P ⋙ Ψ`:
  `act₂ ≫ e = S(e) ≫ (S.commShiftIso n) ≫ act₁[n]`. The objects `P B`, `Ψ(P B)`,
  the maps and `e` are separate arguments, related to the functors by equalities
  and heterogeneous equalities.
- `stalkAction_heq_aux`: two endomorphisms `R(adj.homEquiv (cT ≫ LT(ε) ≫ T))`
  formed with an adjunction `F ⊣ G`, a functor `R` and `cT : F ≅ F ⋙ LT` from
  equal objects and heterogeneously equal maps `T` are heterogeneously equal.
- `iso_chain_hom_comm`: if `e₁ : M₂ ≅ M₁`, `e₂ : M₂ ≅ M₃` and `e₃ : M₃ ≅ M₄`
  intertwine endomorphisms `a₂` with `a₁`, `a₂` with `a₃` and `a₃` with `a₄`,
  then `e₁⁻¹ ≫ e₂ ≫ e₃` intertwines `a₁` with `a₄`.
- `isIso_map_iff_of_iso_comp`: for `H ≅ F ⋙ G`, `H.map g` is invertible if and
  only if `G.map (F.map g)` is.

Nearby cycles and shifts, for any chart `f` over `ι`:

- `chartNearbyCyclesShiftIso Λ f B n : chartNearbyCycles (B[n]) ≅
  (chartNearbyCycles B)[n]` is the component at `B` of the shift compatibility
  of the composite `L(p)^* ⋙ Ψ`. (The Library's `chartNearbyShiftIso` in
  `LocalFourierComparison` is the shift compatibility of `Ψ` alone.)
  `chartNearbyCyclesShiftIso_hom_heq` records its hom as a heterogeneous
  equality.
- `nearbyCyclesAction_shift`: `chartNearbyCyclesShiftIso` carries
  `nearbyCyclesAction` on `Ψ(B[n]^nr)` to the shifted maps
  `shiftedActionMaps Λ (chartNearbyCycles B) (nearbyCyclesAction B) n` on
  `Ψ(B^nr)[n]`.

Comparison of the two stalk actions:

- `arithmeticNearbyStalkAction_eq_pointStalkAction`: the arithmetic action
  `arithmeticNearbyStalkAction` on the stalk of the nearby cycles of `B` at a
  point `x` is the stalk action `pointStalkAction` of the complex
  `chartNearbyCycles B` on the strict special fibre with the maps
  `nearbyCyclesAction B`.
- `rationalNearbyStalkAction_eq_rationalPointStalkAction`: the same equality at
  the lift of a rational special point, for `rationalNearbyStalkAction` and
  `rationalPointStalkAction`.

The identity chart of an end trait:

- `strictTraitGenericPoint_comp_endStrictRingHom`: the generic point of the
  strict target trait lies over the generic point of `S`, through `j`.
- `identityChartGenericMap k e`: the map from the generic fibre of the
  nearby-cycles model of the identity chart to `η`, and
  `traitNearbyModel_ε_comp_projection`: the map `ε` of the generic fibre
  followed by `p` equals `identityChartGenericMap k e ≫ j`.
- `isIso_identityChartNearbyCycles_map`: a map `g : B ⟶ B'` of complexes on `S`
  with `j^* g` invertible has invertible nearby cycles `Ψ(L(p)^* g)`.
- `extensionShiftMap k Λ e B C c : (j_! C)[1] ⟶ B`, for `c : j^* B ≅ C[1]`: the
  commutation of `j_!` with the shift, `j_!` of `c⁻¹`, and the counit of
  `j_! ⊣ j^*`. The instance `isIso_extensionShiftMap` states that `j^*` of it is
  invertible.

Main results:

- `extensionNearbyStalkIso k Λ e B C c x`: at a point `x` of the strict special
  fibre, the isomorphism from the stalk cohomology in degree `-1` of
  `chartNearbyCycles B` to the stalk cohomology in degree `0` of
  `chartNearbyCycles (j_! C)`.
- `extensionNearbyStalkIso_hom_comm`: it intertwines the stalk actions
  `pointStalkAction` induced by `nearbyCyclesAction B` and by
  `nearbyCyclesAction (j_! C)`, for every `σ`, `hσ`, `τ` and `hx`.
- `nearbyStalk_isEquivariantlyIsomorphic_genericStalk`: at the lift of the
  closed point `endClosedPoint k`, the family
  `σ ↦ H^{-1}(rationalPointStalkAction (chartNearbyCycles B) (nearbyCyclesAction B) σ)`
  is equivariantly isomorphic (`IsEquivariantlyIsomorphic`) to
  `σ ↦ H^0(rationalNearbyStalkAction (j_! C) σ)`, for any coefficient ring `Λ`.
- `nearbyStalk_isEquivariantlyIsomorphic_endGenericStalkAction`: the same for
  `ℓ`-adic coefficients `Profinite.padicAlgClRingObj ℓ`, with the second family
  `endGenericStalkAction k ℓ e C`.

## Proofs

`isIso_identityChartNearbyCycles_map`: `Ψ` is `Lε^* ⋙ Rj'_* ⋙ Li^*` for the
nearby-cycles model. By `traitNearbyModel_ε_comp_projection`,
`L(ε)^* (L(p)^* g)` is identified with `L(identityChartGenericMap)^* (j^* g)`
through the composition isomorphisms `leftDerivedUpperStarComp` and
`leftDerivedUpperStarCompOfEq`, so it is invertible, and so are its images
under `Rj'_*` and `Li^*`.

`isIso_extensionShiftMap`: by the triangle identity, the unit of `j_! ⊣ j^*` at
`j^* B` followed by `j^*` of the counit at `B` is the identity; the unit is
invertible for the open immersion `j`, hence so is `j^*` of the counit, and
`j^*` of `extensionShiftMap` is a composite of isomorphisms.

`nearbyCyclesAction_shift`: `nearbyCyclesAction` is the component of
`α ≫ Ψ(κ⁻¹)` for the pullback exchange `α` of the Galois automorphism of the
nearby-cycles model and the composition isomorphism `κ` of derived pullbacks,
both compatible with the shifts; `semilinear_shift_aux` applies. Its proof forms
the natural transformation `τ : (P ⋙ Ψ) ⋙ S ⟶ P ⋙ Ψ` from `α` and `κ⁻¹`, which
commutes with the shifts, and uses `NatTrans.shift_app_comm`.

`arithmeticNearbyStalkAction_eq_pointStalkAction`: both actions are
`R(adj.homEquiv (cT ≫ LT(ε) ≫ T))` for the same adjunction, with semilinear
transports `T` that agree by definition; `stalkAction_heq_aux` applies, with
`pointStalkAction_eq_transport`.

`extensionNearbyStalkIso` is the composite of
`(pointStalkCohomologyMapIso (Ψ(L(p)^* extensionShiftMap)))⁻¹`,
`pointStalkCohomologyMapIso (chartNearbyCyclesShiftIso (j_! C) 1)` in degree
`-1` and `pointStalkCohomologyShiftIso` from degree `-1` of `(Ψ j_! C)[1]` to
degree `0` of `Ψ j_! C`. `extensionNearbyStalkIso_hom_comm` applies
`iso_chain_hom_comm` to `pointStalkCohomologyMapIso_hom_comm` with
`nearbyCyclesAction_naturality`, to `pointStalkCohomologyMapIso_hom_comm` with
`nearbyCyclesAction_shift`, and to
`pointStalkCohomologyShiftIso_hom_comm_shiftedActionMaps`. The rational
statements specialize it to the lift of the closed point with
`strictRingGalois_comp_endStrictRingHom`, `strictResidueGalois` and
`rationalStrictChartPoint_galois`, and rewrite the second family by
`rationalNearbyStalkAction_eq_rationalPointStalkAction`.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil*, Publ. Math. IHÉS 65 (1987). The local Fourier transforms
of Définition (2.4.2.3), printed p. 163, are Galois modules read off stalks of
vanishing cycles in shifted degrees, and the proof of Proposition (2.5.3.1),
printed pp. 166–167, identifies such stalks with the generic stalks of explicit
sheaves on the punctured traits. The module proves the formal step that the
nearby-cycle stalk of a complex on the end trait, in degree `-1`, is the generic
stalk of its restriction `C` when that restriction is `C[1]`, compatibly with
the Galois actions; it is derived from the functoriality and shift
compatibility of nearby cycles and from the adjunction `j_! ⊣ j^*`.
