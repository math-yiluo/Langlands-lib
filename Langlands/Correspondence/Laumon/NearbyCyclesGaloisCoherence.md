# Coherence of the composition isomorphisms of derived pullbacks

The module `Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence` proves coherence
lemmas for derived pullbacks `L(p)^*` of pro-étale module objects with condensed
coefficients `Λ`. It imports only weil-conjectures modules (commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), whose module names are given below without the
prefix `WeilConjectures.SixFunctors`. For `h : p ≫ q = pq`,
`leftDerivedUpperStarCompOfEq Λ h : L(pq)^* ≅ L(q)^* ⋙ L(p)^*` is the composition isomorphism
transported along `h` (`NearbyCycles.HomComp`). `leftDerivedUpperStarId Λ X : L(𝟙 X)^* ≅ 𝟭` is
the identity isomorphism (`ProEtale.ModuleObject.Derived.UpperStarCoherence`).

## Abstract lemmas

- `comp_inv_comp_inv_eq_inv_aux`: if `x ≫ y = z ≫ w` with `x`, `z`, `w` isomorphisms, then
  `y ≫ w⁻¹ ≫ z⁻¹ = x⁻¹`.
- `homEquiv_comp_aux` takes an adjunction `F ⊣ G` with counit `ε`, natural transformations
  `cT : F ⟶ F ⋙ LT`, `cT'`, `cTT'` and `ce : LTT' ⟶ LT' ⋙ LT`, and maps `tr : LT St ⟶ St` and
  `tr' : LT' St ⟶ St`. If the transformations are compatible at `G St`, it proves the
  following. The adjoint of `cTT' ≫ LTT'(ε) ≫ ce ≫ LT(tr') ≫ tr` is the composite of the
  adjoint of `cT' ≫ LT'(ε) ≫ tr'` with that of `cT ≫ LT(ε) ≫ tr`. The proof combines
  `Adjunction.homEquiv_naturality_left`, `Adjunction.homEquiv_counit` and the naturality of
  `cT` and `ce`.

## Composition isomorphisms

- `leftDerivedUpperStarCompOfEq_hom_app_eq` writes the transported isomorphism as an
  `eqToHom` followed by `leftDerivedUpperStarComp`.
- `leftDerivedUpperStarCompOfEq_hom_app_assoc` is associativity for `W → X → Y → Z` with
  arbitrary factorizations `ab`, `bc`, `abc`. It reduces by `subst` to
  `leftDerivedUpperStarComp_assoc_app` (`ProEtale.ModuleObject.Derived.UpperStarCoherence`).
  `leftDerivedUpperStarCompOfEq_inv_app_assoc` is the same law for the inverses, obtained with
  `comp_inv_comp_inv_eq_inv_aux`.
- `leftDerivedUpperStarCompOfEq_inv_app_assoc_of_heq` is the inverse form for endomorphisms
  `a`, `b`, `ab` of `X` over `c : X ⟶ Z`. It takes an object `P` with `Lc^* K = P` and morphisms
  `y`, `z`, `w`, each heterogeneously equal to an inverse composition isomorphism at `K`.
- `eqToHom_comp_leftDerivedUpperStarCompOfEq_inv_app` treats `a = 𝟙` and `h : a ≫ q = q`.
  After an `eqToHom`, the inverse isomorphism of `h` at `K` is `leftDerivedUpperStarId` at
  `Lq^* K`. It follows from `leftDerivedUpperStarCompOfEq_hom_app_comp_leftDerivedUpperStarId`
  (`NearbyCycles.AutActionTrivial`).

## Identities

- `pullbackSquareComparison_hom_app_comp_map_of_eq_id`: in a square `x ≫ s = T ≫ x` with
  `T = 𝟙` and `s = 𝟙`, the pullback comparison followed by `Lx^*` of the identity isomorphism
  is the identity isomorphism. It uses `pullbackSquareComparison_hom_app_id_right`
  (`NearbyCycles.ExchangeId`).
- `homEquiv_eq_id_of_eq_id` takes `π = toSpecZ Y`, `T = 𝟙 Y`, and a map `tr` equal to the
  identity isomorphism. For the adjunction `Lπ^* ⊣ Rπ_*`, it proves that the adjoint of
  `cT ≫ LT^*(ε) ≫ tr` is the identity.

## Morphisms of nearby-cycles models

`pullbackExchange_app_eq_of_eq_id` compares two morphisms of models `φ : M.Hom M f f'` and
`ψ : M.Hom M (𝟙 X) (𝟙 X')` with `f = 𝟙` and `f' = 𝟙`. If they have the same components on
total spaces and generic fibres, their pullback exchanges
(`NearbyCyclesModel.Hom.pullbackExchange`, `NearbyCycles.Exchange`) agree up to `eqToHom`s.
After `subst`, the two morphisms are equal by their structure, and the `eqToHom`s are
identities.

Several lemmas take objects and morphisms as separate arguments, with equations or
heterogeneous equalities tying them to the canonical ones. This lets them apply to terms that
write the same objects through other abbreviations, without unfolding the composition
isomorphisms.
