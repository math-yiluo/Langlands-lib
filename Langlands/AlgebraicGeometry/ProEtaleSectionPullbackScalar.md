# Pulling back global sections multiplied by scalars

Module `Langlands.AlgebraicGeometry.ProEtaleSectionPullbackScalar`, namespace
`Langlands.AlgebraicGeometry`.

Let `Λ` be a commutative condensed coefficient ring (a commutative monoid object in sheaves of
abelian groups on `Profinite`) and `N` a module object over `condensedRingObj Λ B` on the
pro-étale site of a scheme `B`. A global section of the pullback `(b)^*⟦Λ⟧ N` along `b : T ⟶ B`
is a morphism `w : 𝟙 ⟶ (b)^*⟦Λ⟧ N` from the monoidal unit. For `a : S ⟶ T` and `h : a ≫ b = t`,
weil-conjectures defines the pulled-back section `upperStarSectionMap Λ a h N w`, namely
`ε ≫ (a)^*⟦Λ⟧ w ≫ (upperStarComp Λ a b).inv`, transported along `h`, where `ε : 𝟙 ≅ (a)^*⟦Λ⟧ 𝟙`
is the unit comparison of the monoidal functor `(a)^*⟦Λ⟧`.

## General `Λ`

- `upperStarSectionMap_unit_comp`: for an endomorphism `f` of the unit on `T`,
  `upperStarSectionMap Λ a h N (f ≫ w)` is `(ε ≫ (a)^*⟦Λ⟧ f ≫ ε⁻¹) ≫ upperStarSectionMap Λ a h N w`.
  Proof: unfold `upperStarSectionMap`, split `(a)^*⟦Λ⟧ (f ≫ w)` by `Functor.map_comp`, and cancel
  `ε⁻¹ ≫ ε`.
- `isIso_upperStarSectionMap` (instance): if `w` is an isomorphism, so is its pullback; after
  unfolding, every factor is an isomorphism.
- `εIso_hom_comp_map_comp_εIso_inv_eq` (descent of a scalar): let `h : m ≫ a = a` with
  `a : Y ⟶ B`, `m : Y ⟶ Y`, and let `p : Z ⟶ Y`, `g : Z ⟶ Z`, `x : Z ⟶ B` with `p ≫ a = x`,
  `g ≫ x = x` and `g ≫ p = p ≫ m`. Let `w : 𝟙 ⟶ (a)^*⟦Λ⟧ N` be an isomorphism. If pulling the
  section `upperStarSectionMap Λ p _ N w` back along `g` multiplies it by an endomorphism `s` of
  the unit on `Z`, then `ε ≫ (p)^*⟦Λ⟧ (upperStarSectionMap Λ m h N w ≫ w⁻¹) ≫ ε⁻¹ = s`.
  Proof: the weil-conjectures lemmas `upperStarSectionMap_upperStarSectionMap` (pulling back
  twice is pulling back along the composite) and `upperStarSectionMap_congr` (the composites
  `g ≫ p` and `p ≫ m` give the same section) turn both sides, composed with the isomorphism
  `upperStarSectionMap Λ p _ N w`, into the pullback of `m^* w` along `p`; writing
  `m^* w = (m^* w ≫ w⁻¹) ≫ w` and using `upperStarSectionMap_unit_comp` gives the claim after
  cancelling the monomorphism `upperStarSectionMap Λ p _ N w`.

## `Λ = ℚ̄_ℓ`

Here `scalarEndRingHom ℓ Y : ℚ̄_ℓ →+* End 𝟙` (weil-conjectures) is the action of constants on the
unit of `ℚ̄_ℓ`-module objects on a scheme `Y`.

- `bijective_scalarEndRingHom`: on `Spec Ω`, `Ω` a separably closed field, `scalarEndRingHom` is
  bijective. Proof: by `endTensorUnitRingEquiv_scalarEndRingHom` (weil-conjectures) it is the
  inverse of the ring isomorphism `endTensorUnitRingEquiv ℓ Ω`.
- `eq_scalarEndRingHom_of_εIso_conj`: let `p : Z ⟶ Y` with `scalarEndRingHom ℓ Y` surjective and
  `scalarEndRingHom ℓ Z` injective. If an endomorphism `d` of the unit on `Y` satisfies
  `ε ≫ (p)^*⟦ℚ̄_ℓ⟧ d ≫ ε⁻¹ = scalarEndRingHom ℓ Z c`, then `d = scalarEndRingHom ℓ Y c`.
  Proof: write `d = scalarEndRingHom ℓ Y c'`; the weil-conjectures lemma
  `εIso_hom_comp_map_scalarEndRingHom_comp_εIso_inv` says that the conjugated pullback of
  `scalarEndRingHom ℓ Y c'` is `scalarEndRingHom ℓ Z c'`, so `c' = c` by injectivity.

The module removes the instance `ModuleRingedComparison.internalPullMonoidal`, so that `ε` is the
unit comparison of the monoidal structure `CondensedRing.monoidal_upperStar` used by
`upperStarSectionMap` and `scalarEndRingHom`.

These statements are internal to the Library. They are the step "a Galois automorphism fixing
a geometric point acts on the fibre by a scalar, and this scalar descends" used for
Laumon (1987), (2.1.2.1), in the module
`Langlands.Correspondence.Laumon.UnramifiedLineResidueScalarProof`.
