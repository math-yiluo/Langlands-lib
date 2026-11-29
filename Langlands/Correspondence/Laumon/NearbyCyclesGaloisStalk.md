# The laws of the arithmetic Galois action on the stalks of nearby cycles

The module `Langlands.Correspondence.Laumon.NearbyCyclesGaloisStalk` proves the laws of
`NearbyStalkGaloisStatement` ([statement](NearbyCycles.md)) about the stalks at a point
`x : Spec F ⟶ strictChartSpecial ι f`. These laws cover `arithmeticNearbyStalkMove`,
`arithmeticNearbyStalkTransport` and `arithmeticNearbyStalkAction`. They are deduced from the
laws on the nearby cycles proved in `NearbyCyclesGaloisAction`.

Write `N_σ = nearbyCyclesAction Λ f B σ hσ` and `s_σ = strictChartSpecialGalois f σ hσ`.
For a ring map `τ : F →+* F`, write `T_τ = Spec.map (CommRingCat.ofHom τ)` and let `hx` be a
proof of `x ≫ s_σ = T_τ ≫ x`.

## Abstract lemmas

- `transport_comp_aux` proves the composition law of transports `T = θ_K ≫ Lx(A)` on
  `St = Lx K`, where the `θ` are pullback comparisons. It follows from the pasting law of the
  `θ` and the composition law of the actions `A`.
- `stalkAction_comp_aux` proves the composition law of the maps `R(adj.homEquiv (cT ≫ LT(ε) ≫ T))`
  on `R(G St)`. It follows from the composition law of the transports `T`, the compatibility
  of the isomorphisms `cT`, and `homEquiv_comp_aux` of `NearbyCyclesGaloisCoherence`.

Objects and maps are again separate arguments, tied to the canonical ones by equations or
heterogeneous equalities.

## Coherence

- `leftDerivedUpperStarCompOfEq_hom_app_assoc'` restates `leftDerivedUpperStarCompOfEq_hom_app_assoc`
  with the object of the second isomorphism left to unification.
- `map_homEquiv_eq_id_of_eq_id_of_heq` lifts `homEquiv_eq_id_of_eq_id` through the derived
  coefficient sections `(condensedRingCoefficientSections Λ specZ).rightDerivedFunctor`.
- `specMap_ofHom_comp_ofHom`, `specMap_ofHom_id` and `specMap_ofHom_eq_id_of_eq` give the laws of
  `T_τ` under composition and identity.

## The stalk laws

- `isIso_arithmeticNearbyStalkMove`: the moving map is the composite of the isomorphism
  `leftDerivedUpperStarComp Λ x s_σ` at the nearby cycles with `Lx^*(N_σ)`, which is an
  isomorphism by `isIso_nearbyCyclesAction`.
- `arithmeticNearbyStalkTransport_eq`: the transport for `hx` is the pullback comparison of
  the square `CommSq.mk hx` at `chartNearbyCycles Λ ι f B`, followed by `Lx^*(N_σ)`. It uses
  `pullbackSquareComparison_hom_app` (weil-conjectures
  `SixFunctors.ProEtale.ModuleObject.Derived.SquareComparisonCoherence`).
- `arithmeticNearbyStalkTransport_mul`: the composition law of the transports for `σ * σ'` and
  `τ.comp τ'`, for any proof `e` of `T_τ ≫ T_τ' = T_{τ.comp τ'}`. It combines the pasting law
  `pullbackSquareComparison_hom_app_paste_of_eq` (`SixFunctors.NearbyCycles.HomComp`) with
  `nearbyCyclesAction_mul` through `transport_comp_aux`.
- `arithmeticNearbyStalkAction_mul`: the action of `(σ * σ', τ.comp τ')` on the coefficient
  complex is the action of `(σ', τ')` followed by that of `(σ, τ)`. It applies
  `stalkAction_comp_aux` to `arithmeticNearbyStalkTransport_mul` and to the associativity
  `leftDerivedUpperStarCompOfEq_hom_app_assoc'` for `T_τ`, `T_τ'` and `toSpecZ`.
  `arithmeticNearbyStalkAction_mul_of_eq` is the same law for a ring map `ττ` equal to
  `τ.comp τ'`.
- `arithmeticNearbyStalkAction_eq_id_of_eq`: for `σ = 1` and any `τ` equal to
  `RingHom.id F`, the action is the identity. By `arithmeticNearbyStalkTransport_eq`,
  `pullbackSquareComparison_hom_app_comp_map_of_eq_id` and `nearbyCyclesAction_one`, the
  transport is the identity isomorphism after an `eqToHom`. Then
  `map_homEquiv_eq_id_of_eq_id_of_heq` applies. The lemma is stated for a variable `τ` so that
  the composition isomorphism of `T_τ ≫ toSpecZ _ = toSpecZ _` in the action is that of a
  variable. `arithmeticNearbyStalkAction_one` is the case `τ = RingHom.id F`.
- `arithmeticNearbyStalkAction_congr` transports the action along an equality `τ = τ'`.

The weil-conjectures modules cited are at commit `a25955cde4f85f67bef3149a6efc3efe20c22132`.
