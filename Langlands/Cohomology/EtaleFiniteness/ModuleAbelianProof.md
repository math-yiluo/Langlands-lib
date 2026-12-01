# Module and abelian étale cohomology agree: proof

This module proves the proposition
`Langlands.Cohomology.EtaleModuleAbelianCohomologyStatement` of
`Langlands.Cohomology.EtaleFiniteness.ModuleAbelianStatement`:

```
theorem Langlands.Cohomology.etaleModuleAbelianCohomology (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] (R : Type u) [CommRing R] :
    EtaleModuleAbelianCohomologyStatement X R
```

For a sheaf `T` of `R`-modules on the small étale site of `X`, an abelian
sheaf `G` in `Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}` with a
presheaf isomorphism `G.obj ≅ T.obj ⋙ forget₂ ⋙ AddCommGrpCat.uliftFunctor`,
and `q : ℕ`, it gives an additive equivalence between
`(EtaleDerivedSections.cohomology X R q).obj T` (the degree-`q` derived global
sections computed among sheaves of `R`-modules) and `Sheaf.H G q`.

## Source

The Stacks Project, *Cohomology on Sites*, Lemma 21.12.4 (Tag 03FD):
cohomology of an `𝒪`-module computed in `Mod(𝒪)` equals the cohomology of
its underlying abelian sheaf. Registered source
`stacks-03FD-cohomology-of-modules-html-2026-11-30`.
[Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD).

The Stacks proof shows that `H^i(U, 𝓘_ab) = 0` for `i > 0` and every injective
`𝒪`-module `𝓘`, by applying Lemma 21.10.9 (vanishing of cohomology from
vanishing of Čech cohomology), whose Čech hypothesis Lemma 21.12.3 supplies,
and concludes by uniqueness of universal δ-functors. The Lean proof uses the
same vanishing and replaces the δ-functor argument by the comparison of
derived functors of a composite `F ⋙ G` whose first factor is exact and sends
injective objects to `G`-acyclic objects.

The hypotheses `CompactSpace X` and `QuasiSeparatedSpace X` of the statement
are not used by the proof: every step holds for an arbitrary scheme.

## Constant presheaves of rings (`ConstantRingPresheafModules`)

For a category `C` and a commutative ring `R : Type v`:

- `ring R : Cᵒᵖ ⥤ RingCat.{v}` is the constant presheaf of rings with value
  `R`.
- `toPresheafOfModules R : (Cᵒᵖ ⥤ ModuleCat.{v} R) ⥤ PresheafOfModules (ring R)`
  views a presheaf of `R`-modules as a module over the constant presheaf of
  rings (Mathlib's `PresheafOfModules.ofPresheaf` on the underlying abelian
  presheaf; the restriction maps are `R`-linear). `toPresheafOfModulesObj` is
  its object part.
- `ofPresheafOfModules R` is the inverse construction, with object part
  `ofPresheafOfModulesObj`: each value of a presheaf of modules over `ring R`
  is an `R`-module, and the restriction maps are `R`-linear.
- `equivalence R : (Cᵒᵖ ⥤ ModuleCat.{v} R) ≌ PresheafOfModules (ring R)`;
  both composites are the identity on every value, so the unit and counit
  have identity components.
- `injective_toPresheafOfModules_obj`: an injective presheaf of `R`-modules
  stays injective in `PresheafOfModules (ring R)`, since equivalences
  preserve injective objects.

## Underlying abelian sheaves (`EtaleModuleAbelian`)

Fix `X : Scheme.{u}` and a commutative ring `R : Type u`. The étale site
`X.Etale` has objects in `Type (u + 1)` and morphisms in `Type u`.

- `liftForget R : ModuleCat.{u} R ⥤ AddCommGrpCat.{u + 1}` is the underlying
  abelian group followed by `AddCommGrpCat.uliftFunctor`.
- Instance `liftForget_hasSheafCompose`: `liftForget R` sends étale sheaves to
  sheaves. Composed with the forgetful functor of `AddCommGrpCat.{u + 1}` it
  is the forgetful functor of `ModuleCat R` followed by `uliftFunctor`, which
  preserves limits of size `(u, u + 1)` because the forgetful functor is a
  right adjoint. The forgetful functor of `AddCommGrpCat.{u + 1}` reflects
  isomorphisms and preserves limits, hence reflects limits (shrunk to size
  `(u, u + 1)` by `reflectsLimitsOfSize_shrink`), so `liftForget R` preserves
  those limits and Mathlib's `hasSheafCompose_of_preservesLimitsOfSize`
  applies.
- Instance `forget₂_hasSheafCompose`: the underlying abelian presheaf
  `T.obj ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}` of an étale sheaf
  of modules is a sheaf. Its composite with `AddCommGrpCat.uliftFunctor` is a
  sheaf by the previous instance, and Mathlib's
  `Presheaf.isSheaf_of_isSheaf_comp` descends the sheaf condition along this
  functor, which reflects the relevant limits.
- `sheafForget₂ X R`: the resulting functor
  `sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})`.
  It is additive; it preserves finite limits because its composite with
  `sheafToPresheaf` is objectwise forgetting, and `sheafToPresheaf` reflects
  them; it preserves finite colimits because it is isomorphic (package
  isomorphism `sheafToPresheafCompWhiskeringRightCompPresheafToSheafIso`) to
  forgetting followed by sheafification, a left adjoint: `forget₂` is left
  adjoint to coinduction `ModuleCat.coinduce R` (`A ↦ Hom_ℤ(R, A)`, package
  adjunction `ModuleCat.forget₂CoinduceAdj`), and `Sheaf.adjunction` lifts the
  adjunction to sheaves.
- `sheafULift X`: `sheafCompose` with `AddCommGrpCat.uliftFunctor.{u + 1, u}`.
  It is additive, and it preserves homology by the package theorem
  `AlgebraicGeometry.Scheme.etale_ulift_preservesHomology`, hence finite
  limits and colimits.
- `liftSheaf X R := sheafForget₂ X R ⋙ sheafULift X`; it is exact. On a
  sheaf `T` its presheaf is `T.obj ⋙ forget₂ ⋙ AddCommGrpCat.uliftFunctor`
  by definition.
- `terminalEvaluation X A`: evaluation of sheaves with values in `A` at the
  terminal object `⊤_ X.Etale` (global sections).
- `freeYonedaTerminalIso X`: the free abelian presheaf on the presheaf
  represented by `⊤_ X.Etale` is the constant presheaf `ULift ℤ`; each value
  is the free abelian group on the one-element set of maps to the terminal
  object (`FreeAbelianGroup.uniqueEquiv`), and naturality is checked on
  generators, which both go to `1`.
- `cohomologyTerminalEquiv X F q : Sheaf.H' F q (⊤_ X.Etale) ≃+ Sheaf.H F q`
  for `F` in `Sheaf X.smallEtaleTopology AddCommGrpCat.{u}`: `Sheaf.H'` at
  `U` is `Ext` out of the sheafified free abelian presheaf on `yoneda.obj U`,
  and `Sheaf.H` is `Ext` out of the constant sheaf `ULift ℤ`; precomposition
  (`Abelian.Ext.precompAddEquiv`) with the sheafification of
  `freeYonedaTerminalIso` identifies them.

## Injective sheaves of modules are acyclic

`isZero_rightDerived_terminalEvaluation_forget₂`: for an injective `I` in
`Sheaf X.smallEtaleTopology (ModuleCat.{u} R)` and `n : ℕ`, the
`(n + 1)`-st right derived functor of `terminalEvaluation X AddCommGrpCat.{u}`
vanishes on `(sheafForget₂ X R).obj I`. Steps:

1. `I.obj` is an injective presheaf of `R`-modules: `sheafToPresheaf` is right
   adjoint to sheafification, which is exact, so it preserves injectives
   (`Adjunction.map_injective`).
2. By `injective_toPresheafOfModules_obj` it is an injective presheaf of
   modules over `ring R`, so the package theorem
   `injective_presheaf_module_nerve_acyclic` gives that the presheaf Čech
   complex `presheafCechComplex f` of the underlying abelian presheaf has no
   cohomology in positive degrees, for every arrow `f` of presheaves of sets.
3. The package criterion `Sheaf.isZero_H'_of_presheafCech_vanishing` turns
   this into `Sheaf.H' _ (n + 1) (⊤_ X.Etale) = 0`.
4. `cohomologyTerminalEquiv` and the package theorem
   `Sheaf.cohomology_nonempty_addEquiv_rightDerived_evaluation_succ` (for the
   terminal object) identify this group with the derived evaluation, which
   is therefore zero.

`rightAcyclic_liftSheaf_obj`: `(liftSheaf X R).obj I` is acyclic for
`terminalEvaluation X AddCommGrpCat.{u + 1}`. The package theorem
`AlgebraicGeometry.Scheme.exists_etale_ulift_injectiveResolution` lifts an
injective resolution of `(sheafForget₂ X R).obj I` to one of its lift whose
evaluation complex at `⊤_ X.Etale` is isomorphic to the `uliftFunctor` image
of the original evaluation complex. Since `uliftFunctor` preserves homology
(`ShortComplex.mapHomologyIso`), the derived evaluation in degree `n + 1` is
the lift of the previous zero group.

## The main theorem

Let `Γ'` be `terminalEvaluation X AddCommGrpCat.{u + 1}`. Take `T`, `G`, a
presheaf isomorphism `eG : G.obj ≅ ((liftSheaf X R).obj T).obj` and `q`:

1. `Functor.rightDerivedCompObjIso` (exact `liftForget R`) gives
   `R^q(Γ ⋙ liftForget) T ≅ liftForget (R^q Γ T)`, where `Γ` is
   `EtaleDerivedSections.sections X R`.
2. `EtaleDerivedSections.sectionsIso` identifies `Γ` (Mathlib's `Sheaf.Γ`)
   with sections over `⊤_ X.Etale`, so `Γ ⋙ liftForget ≅ liftSheaf X R ⋙ Γ'`;
   `Functor.rightDerivedObjIsoOfIso` transports the derived functors.
3. The package theorem `Functor.rightDerivedCompIsoOfExactOfRightAcyclic`,
   with `rightAcyclic_liftSheaf_obj`, gives
   `R^q(liftSheaf ⋙ Γ') T ≅ R^q Γ' ((liftSheaf X R).obj T)`.
4. `fullyFaithfulSheafToPresheaf` turns `eG` into an isomorphism of sheaves,
   so the last group is `R^q Γ' G`.
5. `R^q Γ' G ≃+ Sheaf.H G q`: in degree `0` by `Γ'.rightDerivedZeroIsoSelf`
   and `Sheaf.H.equiv₀` at the terminal object, in degree `n + 1` by
   `Sheaf.cohomology_nonempty_addEquiv_rightDerived_evaluation_succ`.

The composite, preceded by `AddEquiv.ulift`, is the required additive
equivalence `(EtaleDerivedSections.cohomology X R q).obj T ≃+ Sheaf.H G q`.
