# Cohomological dimension of a scheme of finite type over a separably closed field: proof

This module proves the proposition
`Langlands.Geometry.EtaleDerivedSections.TorsionCohomologicalDimensionStatement` of
`Langlands.Geometry.EtaleCohomologicalDimensionStatement`:

```
theorem Langlands.Geometry.EtaleDerivedSections.torsionCohomologicalDimension :
    TorsionCohomologicalDimensionStatement.{u}
```

Let `K : Type u` be a separably closed field and `X : Scheme.{u}` a scheme with a morphism
`a : X ⟶ Spec K` that is locally of finite type and quasi-compact, with
`topologicalKrullDim X ≤ d`. Let `F : ModuleSheaf X R` be a sheaf of `R`-modules on the small
étale site of `X`, for a commutative ring `R : Type u`, with `N • 𝟙 F = 0` for some `N ≠ 0`.
Then `(cohomology X R q).obj F` is a subsingleton for every `q > 2 d`, that is,
`H^q(X_ét, F) = 0`.

## Sources

The theorem is SGA 4, Exposé X, Corollaire 4.3 (M. Artin), and J. S. Milne, *Étale cohomology*
(1980), Chapter VI, Theorem 1.1, printed p. 221. The statement page
`EtaleCohomologicalDimensionStatement.md` quotes both and explains how the formal statement
relates to them. This module does not follow either proof directly. It combines two results
that are already formalized:

- the bound for torsion sheaves of abelian groups, which the `weil-conjectures` dependency
  proves for Mathlib's `Sheaf.H` with values in `AddCommGrpCat.{u + 1}`:
  `AlgebraicGeometry.Scheme.subsingleton_H_of_two_mul_lt_of_isSepClosed`, in
  `WeilConjectures/AlgebraicGeometry/Sites/CohomologicalDimension.lean` (package commit
  `a25955cde4f85f67bef3149a6efc3efe20c22132`);
- the comparison of the module cohomology `EtaleDerivedSections.cohomology` with the abelian
  cohomology `Sheaf.H` of the underlying sheaf lifted to `AddCommGrpCat.{u + 1}`:
  `Langlands.Cohomology.etaleModuleAbelianCohomology`, in
  `Langlands.Cohomology.EtaleFiniteness.ModuleAbelianProof`. Mathematically this is Stacks
  Project, *Cohomology on Sites*, Lemma 21.12.4
  ([Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)).

The comparison is the step the statement page names under *Module coefficients*. The torsion
hypothesis is used as it stands: the abelian bound covers every torsion sheaf, so the
statement page's decomposition into `ℓ`-primary parts is not needed.

## The proof

The Lean proof `torsionCohomologicalDimension` takes four steps.

1. *`X` is quasi-compact and quasi-separated.* `LocallyOfFiniteType.isLocallyNoetherian a`
   makes `X` locally Noetherian, since `Spec K` is. Mathlib's instance
   `IsLocallyNoetherian.quasiSeparatedSpace` then gives `QuasiSeparatedSpace X`.
   `QuasiCompact.compactSpace_of_compactSpace a` gives `CompactSpace X`, since `Spec K` is
   compact. These are the hypotheses of the comparison theorem.
2. *The lifted abelian sheaf.* Let `G := (EtaleModuleAbelian.liftSheaf X R).obj F`. The
   functor `liftSheaf` of `ModuleAbelianProof` sends a sheaf of `R`-modules to its underlying
   abelian sheaf followed by the universe lift `AddCommGrpCat.uliftFunctor`. So `G` lies in
   `Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}`, and its presheaf is by definition
   `F.obj ⋙ forget₂ (ModuleCat R) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor`.
3. *`G` is torsion.* The functor `liftSheaf` is additive, so applying it to `N • 𝟙 F = 0`
   gives `N • 𝟙 G = 0` (by `Functor.map_nsmul`, `Functor.map_id` and `Functor.map_zero`).
   `AlgebraicGeometry.Scheme.isTorsion_of_nsmul_id_eq_zero`, with `0 < N` from `N ≠ 0`, then
   gives `G.IsTorsion`.
4. *Bound and transfer.* `subsingleton_H_of_two_mul_lt_of_isSepClosed d a hX G` gives
   `Subsingleton (Sheaf.H G q)` for `q > 2 d`. `etaleModuleAbelianCohomology X R F G`, applied
   to the identity isomorphism of presheaves (step 2) and the degree `q`, gives an additive
   equivalence `(cohomology X R q).obj F ≃+ Sheaf.H G q`. Its underlying equivalence of types
   carries the subsingleton property back to `(cohomology X R q).obj F`
   (`Equiv.subsingleton`).

## The abelian bound in `weil-conjectures`

For orientation, this is how the dependency proves the abelian bound, as its module header
describes it. The bound for a finite-type `K`-scheme of dimension at most `d`, for `K` of
torsion cohomological dimension at most `c`, is
`AlgebraicGeometry.Scheme.subsingleton_H_of_two_mul_add_lt`, and `c = 0` for `K` separably
closed (`AlgebraicGeometry.Scheme.subsingleton_H_of_isSepClosed`). It is proved with the Leray
spectral sequence for the comparison of the étale with the Zariski site. The Zariski
cohomology vanishes above degree `d` by Grothendieck vanishing. The higher direct images
vanish above degree `d + c` by the bound for affine schemes,
`AlgebraicGeometry.Scheme.hasTorsionCohomologicalDimensionLE_of_isAffine`.
