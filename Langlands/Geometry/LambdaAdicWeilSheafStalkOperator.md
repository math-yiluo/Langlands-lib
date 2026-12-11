# The stalk operator of Weil sheaf data as a derived stalk of the Weil structure

The module `Langlands.Geometry.LambdaAdicWeilSheafStalkOperator` computes the stalk operator
`W.stalkOperator j Fj hFj y` of Weil sheaf data `W : WeilSheafData X₀ D L` (module
`Langlands.Geometry.LambdaAdicWeilSheaf`) at a geometric point `y` of the geometric fibre `X̄`
fixed by a lift `Fj` of the `j`-th Frobenius power, `j > 0`. The stalk operator is the Library's
local operator at `y`, extended to `ℚ̄_ℓ` and carried by `D.stalkIso` and `W.iso`. The module
is used by `Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius`.

## Results

- `localOperator_id_eq`: the local operator of `φ : F^* S ⟶ S` for the identity correspondence,
  at a point `x` with `x ≫ F = x`, on the stalk diagram `S ⋙ (x^* ⋙ Γ)`, is the identification
  `x^* = (x ≫ F)^*`, the composition isomorphism `(x ≫ F)^* ≅ F^* ⋙ x^*` and the stalk of `φ`.
- `stalkIso_inv_comp_localOperator_comp_stalkIso_hom`: at such a point, the scalar extension of
  the local operator carried by `D.stalkIso X x` is the identification of the derived stalks at
  `x` and `x ≫ f`, then `proEtaleStalkComp`, then the derived stalk at `x` of
  `D.realization.pullbackCoefficient f φ`. The proof uses the field `D.stalkPullback` and the
  naturality of `D.stalkIso` in the system (`stalkIso_inv_comp_congr_comp_stalkIso_hom` compares
  the stalk comparisons at two equal points).
- `WeilSheafData.stalkOperator_eq`: by the field `W.frobenius` (with its hypothesis `hFr` given
  by `fibreFrobeniusLift_left_eq`), the stalk operator is the identification of the derived
  stalks of the derived carrier at `y` and `y ≫ Fj`, followed by `proEtaleStalkComp` and the
  derived stalk at `y` of `derivedFrobeniusIso`. The isomorphism `W.iso` cancels by the
  naturality of these identifications (`proEtaleStalk_map_comp_eqToHom`,
  `proEtaleStalkComp_hom_naturality`).
- `leftDerivedUpperStarSingleIso f N : Lf^*(N[0]) ≅ (f^* N)[0]`, composed of
  `leftDerivedUpperStarIsoMapDerivedCategory` and `Functor.mapDerivedCategorySingleFunctor`, with
  its compatibilities: with the composition isomorphisms
  (`leftDerivedUpperStarComp_hom_app_single`), with transports along equal morphisms
  (`eqToHom_comp_leftDerivedUpperStarSingleIso_hom`), naturality
  (`leftDerivedUpperStarSingleIso_hom_naturality`, `leftDerivedFunctor_map_singleFunctor_map`),
  and their combination at a fixed point (`eqToHom_comp_leftDerivedUpperStarComp_single`).
- `proEtaleStalk_derivedFrobeniusIso`: let `M = condensedCarrier F`. The identification of the
  derived stalks at `y` and `y ≫ Fj`, followed by `proEtaleStalkComp` and the derived stalk at
  `y` of `derivedFrobeniusIso`, is the degree zero graded piece of
  `leftDerivedUpperStarSingleIso`, then `Ψ[0]`, then its inverse. Here `Ψ` is
  `y^* M = (y ≫ Fj)^* M ≅ y^* Fj^* M`, then `y^*` of `fibreFrobeniusPullbackIso` and of
  `condensedFrobeniusPowIso`. The proof unfolds `derivedFrobeniusIso` into `singlePullbackIso`
  and `singleIso` (`ι_map_singlePullbackIso_hom`, `ι_map_singleIso_hom`) and cancels the
  compatibility isomorphism of the bounded constructible category
  (`comp_map_inv_comp_map_hom_comp`).
- `WeilSheafData.stalkOperator_eq_gradedHom_map`: the stalk operator is that graded piece (the
  two previous results).

## Implementation notes

- `adicStalkDerivedCategory` is the derived category of module objects on the pro-étale site
  used by the package's bounded constructible category,
  `HasDerivedCategory.ofIsGrothendieckAbelian`. It is a local instance of priority 30000 here
  and in `Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius`, so that both modules state
  their results with the same instance.
- In `proEtaleStalk_derivedFrobeniusIso`, the geometric point `y` has source `Spec k̄` with the
  ring structure `Field.toCommRing`. This is the form of the points of `X̄` in `fixedPoints`.
  The default instance `AlgebraicClosure.instCommRing` gives a definitionally equal scheme on
  which the kernel's comparisons are much slower.
- `proEtaleStalk_derivedFrobeniusIso` raises `maxHeartbeats` to 1000000.
