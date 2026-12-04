# Vanishing of stalk cohomology at a separably closed point

Module `Langlands.Correspondence.Laumon.PointStalkVanishing`, namespace
`Langlands.Henniart.Laumon`. Everything in the module is proved.

## Results

Let `Λ` be a commutative ring object of condensed abelian groups, `F` a commutative ring that is
a separably closed field, and `π : Spec F ⟶ Spec ℤ` the structure morphism. Complexes are objects
of the derived category of `condensedRingObj Λ`-modules on the pro-étale site.

- `subsingleton_hom_specZUnitShift`: for a complex `P` on `Spec F` whose `n`-th cohomology
  sheaf is zero, there is at most one morphism `Lπ^*(Λ[-n]) ⟶ P`. Here `Λ[-n]` is
  `specZUnitShift Λ n`, the regular module on `Spec ℤ` placed in degree `n` (module
  `Langlands.Correspondence.Laumon.PointStalkHom`).
- `isZero_pointStalkCohomology`: let `C` be a complex on the special fibre
  `strictChartSpecial ι f` of a strict chart and `x : Spec F ⟶ strictChartSpecial ι f` a point.
  If the `n`-th cohomology sheaf of `C` is zero, then the `n`-th cohomology
  `pointStalkCohomology Λ f C x n` of its stalk coefficient complex at `x` is zero (module
  `Langlands.Correspondence.Laumon.NearbyCycleContinuity`).

## Proof

For the first statement, `Lπ^*(Λ[-n])` is isomorphic to the regular module `R` of
`condensedRingObj Λ (Spec F)` placed in degree `n`. This uses the commutation of `Lπ^*` with
shifts, weil-conjectures' `leftDerivedUpperStarSingleIso` (the derived pullback of a module in
degree zero) and `upperStarObjRegularIso` (the pullback of the regular module). Since `F` is a
separably closed field, `R` is projective in the category of modules on the pro-étale site of
`Spec F` (weil-conjectures' `projective_regular_of_isSepClosed`). For a projective object `R`,
morphisms from `R[-n]` to `P` in the derived category are morphisms from `R` to the `n`-th
cohomology object of `P` (weil-conjectures'
`DerivedCategory.shiftFunctorCompPreadditiveCoyonedaObjSingleFunctorZeroIso`), and these are
zero when that cohomology object is zero.

For the second statement, the `n`-th cohomology sheaf of `Lx^* C` is `x^*` of the `n`-th
cohomology sheaf of `C`, since `x^*` is exact (weil-conjectures'
`leftDerivedUpperStarHomologyIso`). So it is zero. `pointSectionsHomEquiv` (module
`PointStalkHom`) identifies `pointStalkCohomology Λ f C x n` additively with the morphisms
`Lπ^*(Λ[-n]) ⟶ Lx^* C`. By the first statement this group has at most one element, so the
module is zero.

## Provenance

The statement is the standard fact that, at a geometric point, the stalk of the `n`-th
cohomology sheaf of a complex is the `n`-th cohomology of its stalk, in the form needed for the
pro-étale coefficient complexes of the Library. Its use is internal: it turns vanishing of
cohomology sheaves, as in `LocalFourierConcentrationStatement`, into vanishing of the stalk
cohomology modules that enter the local Fourier transforms.
