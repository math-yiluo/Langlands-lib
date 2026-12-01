# Sheaves of modules on the small étale site as abelian sheaves one universe up

Let `R : Type u` be a commutative ring and `X : Scheme.{u}`. The Library's
étale cohomology of sheaves of `R`-modules (`EtaleDerivedSections`) uses
sheaves valued in `ModuleCat.{u} R`, while the weil-conjectures package states
its étale cohomology results for abelian sheaves valued in
`AddCommGrpCat.{u + 1}`. This module passes from the first to the second and
shows that a finite locally constant sheaf of `R`-modules on a quasi-compact
`X` becomes the underlying abelian sheaf of a constructible sheaf of modules
over a finite ring. Only the standard axioms `propext`, `Classical.choice` and
`Quot.sound` are used.

## The lifting functor and its sheaf-theoretic instances

`moduleLiftFunctor R` is `forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙
AddCommGrpCat.uliftFunctor.{u + 1, u}`: forget the `R`-module structure and
lift the values to the universe `u + 1`.

Mathlib's instance `ModuleCat.forget₂AddCommGroup_preservesLimitsOfSize`
uses `UnivLE` to bound the universe of the indexing categories, and the
objects of the small étale site live in `Type (u + 1)`. (The forgetful
functor, being a right adjoint, preserves all limits that exist.) The
construction below does not use limit preservation: it checks the sheaf
condition on underlying sets. The lift puts the abelian values in the
universe used by the weil-conjectures package.

- `isSheaf_comp_moduleLiftFunctor` and the instance
  `hasSheafCompose_moduleLiftFunctor`: composing a sheaf with
  `moduleLiftFunctor R` gives a sheaf. A presheaf of abelian groups is a sheaf
  when its underlying presheaf of types is
  (`Presheaf.isSheaf_iff_isSheaf_forget`); the underlying presheaf of types of
  a sheaf of modules is a sheaf, and `Presieve.isSheaf_comp_uliftFunctor`
  lifts it to the universe `u + 1`.
- `isLocallyInjective_whiskerRight_moduleLiftFunctor` and
  `isLocallySurjective_whiskerRight_moduleLiftFunctor`: whiskering by
  `moduleLiftFunctor R` preserves locally injective and locally surjective
  morphisms of presheaves, because on underlying sets it is the identity up to
  `ULift`; the equalizer and image sieves agree.
- `preservesSheafification_moduleLiftFunctor`: `moduleLiftFunctor R` preserves
  sheafification. A morphism inverted by sheafification of presheaves of
  `R`-modules is locally bijective, its whiskering is then locally bijective,
  and locally bijective morphisms are inverted by sheafification of abelian
  presheaves (`GrothendieckTopology.W_of_isLocallyBijective`). This instance
  makes Mathlib's `constantCommuteCompose` available.

## The underlying abelian sheaf

`moduleLiftSheaf T` is `(sheafCompose X.smallEtaleTopology (moduleLiftFunctor
R)).obj T`, an abelian sheaf valued in `AddCommGrpCat.{u + 1}`. Its underlying
presheaf is `T.obj ⋙ moduleLiftFunctor R` by definition.

- `upperStarModuleLiftSheafIso T U M e`: for an étale `U ⟶ X` and an
  isomorphism `e` between the restriction of `T` to `U`
  (`EtalePullback.restriction`) and the constant sheaf with value `M`, the
  pullback of `moduleLiftSheaf T` along `U ⟶ X` is the constant abelian sheaf
  with value `(moduleLiftFunctor R).obj M`. The pullback along an étale
  morphism is the restriction (`Etale.upperStarIsoLocalizationRestriction`),
  restriction commutes with `sheafCompose` definitionally, and
  `constantCommuteCompose` commutes `sheafCompose` with constant sheaves.
- `sheafFiberModuleLiftSheafIso T U M e t`: for a separably closed field `Ω`
  and `t : Spec Ω ⟶ U`, the stalk of `moduleLiftSheaf T` at the geometric
  point `t ≫ (U ⟶ X)` is `(moduleLiftFunctor R).obj M`. It composes
  `Etale.upperStarCompSheafFiberIso` (stalks of a pullback), the previous
  isomorphism, and the stalk of a constant sheaf
  (`sheafFiberConstantSheafIso`).
- `nsmul_id_moduleLiftFunctor_obj_eq_zero`: if `Nat.card M` divides `N`, then
  `N` kills `(moduleLiftFunctor R).obj M` (`card_nsmul_eq_zero'`).
  `nsmul_id_eq_zero_of_iso`: being killed by `N` transfers along
  isomorphisms.

## Finite locally constant sheaves

`moduleLiftSheaf_properties T hT` assumes `X` quasi-compact and `T`
finite locally constant (`IsFiniteLocallyConstantEtaleSheaf T`: every point of
`X` lies in the image of an étale `U x ⟶ X` on which `T` is isomorphic to the
constant sheaf with a finite value `M x`). It proves that `moduleLiftSheaf T`

1. is killed by some `N ≠ 0`;
2. is locally constant (`IsLocallyConstantSheaf`);
3. has finite stalks at every geometric point `Spec Ω ⟶ X`, `Ω`
   algebraically closed.

Every geometric point `s` with separably closed `Ω` and `s` landing in the
image of `U x` factors through `U x` (`exists_fac_of_etale_of_isSepClosed`),
so its stalk is `(moduleLiftFunctor R).obj (M x)`. Étale morphisms are open,
so the images of the `U x` form an open cover of `X`; by quasi-compactness a
finite set `t` of points suffices, and `N` is the product of the
cardinalities of the `M x` for `x ∈ t`.

1. `N • 𝟙 = 0` is checked on stalks at the geometric points
   `X.algClosurePoint z` (`Scheme.sheafHom_ext_of_sheafFiber_map_algClosurePoint`,
   using that the stalk functor is additive, `sheafFiber_additive`). Each such
   point lies in the image of some `U x` with `x ∈ t`, and `Nat.card (M x)`
   divides `N`.
2. The family `U x ⟶ X`, indexed by all points `x`, is an étale cover over
   which `moduleLiftSheaf T` is constant by `upperStarModuleLiftSheafIso`
   (`Scheme.isConstant_over_iff_upperStar`).
3. The stalk at `s` is isomorphic to `(moduleLiftFunctor R).obj (M x)` with
   `x` the image of `s`, which is finite.

`exists_isConstructibleSheaf_moduleLiftSheaf T hT` is the main statement:
under the same hypotheses there are `N` with `NeZero N`, a sheaf `C` of
`ULift (ZMod N)`-modules valued in `ModuleCat.{u + 1}`, constructible
(`Scheme.IsConstructibleSheaf C`), and an isomorphism from the underlying
abelian sheaf of `C` (`Etale.sheafForget₂`) to `moduleLiftSheaf T`. Since `N`
kills `moduleLiftSheaf T`, the weil-conjectures lemma
`exists_module_sheaf_of_nsmul_id_eq_zero` provides `C` with this isomorphism.
Properties 2 and 3 make `moduleLiftSheaf T` finite locally constant as a sheaf
of sets (`Scheme.finite_local_abelian_forget_iff`); this transfers to the
underlying sheaf of sets of `C`, so `C` is finite locally constant as a sheaf
of modules (`Scheme.IsFiniteLocallyConstantSheaf.of_forget`) and hence
constructible.
