# Invertibility of the generic-fibre comparison

Module `Langlands.Correspondence.Laumon.NearbyGenericFibreIso`. It proves the second part of
`NearbyGenericFibreComparisonStatement` ([statement](NearbyGenericFibre.md)): for every complex
`K` on `X^nr`, the generic-fibre comparison `nearbyGenericFibreComparison Λ ι f K : Ψ_s K ⟶ Ψ_a K`
is an isomorphism.

## Results

- `algebraicTraitNearbyModel_eq ι f`: the model `M_a = algebraicTraitNearbyModel ι f` equals the
  model with the total space, special fibre and `i` of `M_s = traitNearbyModel ι f`, generic fibre
  `algebraicNearbyGeneric ι f`, `j = g ≫ j_s` for `g = algebraicGenericFibreMap ι f`, and its own
  `ε`. The proof rewrites `j_a` as `g ≫ j_s` (`algebraicGenericFibreMap_fst_assoc`); the rest
  holds by definition.
- `isIso_algebraicGenericFibreHom_pullbackExchange_app ι f Λ K`: the pullback exchange of
  `algebraicGenericFibreHom ι f : M_a ⟶ M_s` is invertible at `K`. This is the weil-conjectures
  theorem `NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isUniversalHomeomorphism_of_eq`.
  It applies to a morphism of models that is the identity on total spaces and a universal
  homeomorphism `r` on generic fibres, with source model equal to
  `⟨N.total, G, r ≫ N.j, N.i, ε'⟩`. Here `N = M_s`, `r = g`, whose universal homeomorphy is
  `isUniversalHomeomorphism_algebraicGenericFibreMap`
  ([`NearbyGenericFibreLift`](NearbyGenericFibreLift.md)), and the equation of models is
  `algebraicTraitNearbyModel_eq`.
- `isIso_nearbyGenericFibreComparison ι f Λ K`: the comparison is the composite of the inverse of
  the identification `L(𝟙)^* ≅ 𝟭` on the special fibre, the pullback exchange at `K` and the image
  under `Ψ_a` of the identification `L(𝟙)^* ≅ 𝟭` on `X^nr`. All three are isomorphisms.
