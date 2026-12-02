# The underlying abelian sheaf of an étale inverse image

`Langlands.Cohomology.moduleLiftInverseImageIso` gives an isomorphism
of sheaves on the small étale site of `Z`

```lean
moduleLiftSheaf ((inverseImage g R).obj T) ≅
  (Etale.upperStar AddCommGrpCat.{u + 1} g).obj (moduleLiftSheaf T)
```

Here `g : Z ⟶ Y` is any morphism of schemes in universe `u`, `R : Type u`
is a commutative ring, and `T` is a sheaf of `R`-modules on the small étale
site of `Y`. The functor `moduleLiftFunctor R` forgets the module structure
and lifts the values to `AddCommGrpCat.{u + 1}`.

## Construction

- The Library's `inverseImage` restricts to the affine étale site of `Y`,
  takes the left Kan extension along the opposite of `affineSiteMap g`,
  and sheafifies. `ModuleLiftInverseImage.abelianInverseImage` repeats
  this construction with lifted abelian coefficients.
- Restriction of abelian sheaves to the affine étale site is fully
  faithful by density. The Kan extension and sheafification adjunction
  on the affine source therefore restricts to an adjunction between
  `abelianInverseImage g` and `Etale.lowerStar AddCommGrpCat.{u + 1} g`.
  Uniqueness of left adjoints identifies this abelian inverse image with
  `Etale.upperStar`.
- The pointwise Kan extensions are indexed by essentially small
  costructured arrow categories. The forgetful functor to abelian groups
  and the universe lift preserve the relevant colimits.
  `Functor.leftKanExtensionCompIsoOfPreserves` gives the comparison
  between lifting the Kan extension and taking the Kan extension after
  lifting. Restriction commutes with lifting by composition of
  presheaves, and `preservesSheafification_moduleLiftFunctor` yields the
  sheafification comparison via `sheafComposeNatIso`.

The displayed isomorphism composes these comparisons. It is derived from
the constructions in `Langlands.Geometry.EtaleInverseImage`,
`Langlands.Cohomology.EtaleFiniteness.ModuleSheafLift`, and
`WeilConjectures.SixFunctors.Etale.UpperLowerStar.Defs` (registered source
`formal-arithmetic-geometry-weil-conjectures-a25955c`).
