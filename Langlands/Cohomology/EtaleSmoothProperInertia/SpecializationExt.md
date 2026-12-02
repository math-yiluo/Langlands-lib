# The specialization isomorphism of weil-conjectures on `Ext` groups

The module `Langlands.Cohomology.EtaleSmoothProperInertia.SpecializationExt`
restates the smooth proper specialization theorem of the weil-conjectures
package (Formal Arithmetic Geometry, pinned in the Lean environment) in terms of
`Ext` groups. Coefficient rings `Λ` lie in `Type (u + 1)` and sheaves take values
in `ModuleCat.{u + 1} Λ`, as in weil-conjectures. Mathematically this is the
specialization part of Milne, *Étale cohomology* (1980), VI, Corollary 4.2
(printed p. 230). The implemented proof derives it from the weil-conjectures
theorem, not from the book.

## Results

- `bijective_comp_of_isIso_closedGeometricPoint`: let `R` be a strictly
  henselian local ring and `φ` a morphism of `D⁺((Spec R)_ét, Λ)` whose pullback
  to the closed geometric point `Scheme.closedGeometricPoint R` is invertible.
  Then composition with `φ` is bijective on morphisms out of `Λ[0]`, the free
  sheaf on the terminal object placed in degree `0`.
- `bijective_comp_shift_of_isIso_closedGeometricPoint`: the same for every shift
  `Λ[0]⟦k⟧`.
- `bijective_mapExactFunctor_upperStar_of_smooth_of_isProper`: let `R` be
  strictly henselian local and `π : X ⟶ Spec R` smooth and proper. Let
  `t : Spec Ω ⟶ Spec R` be a geometric point (`Ω` separably closed) with base
  change `h : X_t ⟶ X`. Let `N ≠ 0` be invertible in `R` with `N = 0` in `Λ`, and
  `F` a locally constant sheaf of `Λ`-modules on `X_ét`. Then for every `m` the
  pullback along `h` is bijective on `Ext^m(Λ[X], F)`.

## Proofs

For the first result, let `L` be an object of `D⁺((Spec R)_ét, Λ)`. Over a
strictly henselian base, morphisms `Λ[0] ⟶ L` are the sections over the terminal
object of `H⁰(L)` (`Etale.derivedHomToSections`,
`Etale.bijective_derivedHomToSections_terminal`), compatibly with composition
(`Etale.derivedHomToSections_comp`). The pullback to the closed point commutes
with `H⁰`. So `H⁰(φ)` becomes invertible there, and then is invertible on
sections over the terminal object (`Etale.isIso_app_terminal_of_isIso_upperStar_residue_map`).
The shifted form moves the shift to the target with the Library's
`Langlands.CategoryTheory.bijective_comp_shift_iff`: composition with `φ` on
`Hom(Λ[0]⟦k⟧, L)` corresponds to composition with `φ⟦-k⟧` on
`Hom(Λ[0], L⟦-k⟧)`. The pullback to the closed point commutes with shifts, so it
inverts `φ⟦-k⟧` as well.

For the specialization statement, `bijective_mapExactFunctor_iff_plus` of
[DerivedPlusGeneratorDetection](../../CategoryTheory/DerivedPlusGeneratorDetection.md)
turns bijectivity on `Ext^m` into bijectivity of `D⁺(h^*)` on
`Hom(Λ[X][0]⟦-m⟧, F[0])`. By `bijective_comp_unit_iff` for the derived adjunction
`h^* ⊣ h_*` (`Etale.derivedUpperStarLowerStarAdjunctionPlus`), this is
composition with the unit `F[0] ⟶ R h_* h^* F[0]`. The proof moves to the base
through the adjunction `π^* ⊣ R π_*` (the Library's
`Langlands.CategoryTheory.bijective_comp_iff_of_adjunction`), using
`π^* Λ[Spec R] ≅ Λ[X]` (`Etale.singleFreeSheafTerminalUpperStarIso`) and the
shift compatibility of `D⁺(π^*)`. Conjugating by Mathlib's bijections
`Iso.homCongr` of this isomorphism changes the source of the composition maps.
It then
remains to see that `R π_*` of the unit becomes invertible at the closed
geometric point. That is weil-conjectures'
`Etale.isIso_upperStar_map_lowerStar_map_unit_of_smooth_of_isProper`, the
specialization theorem for smooth proper morphisms with torsion coefficients
invertible on the base. The first two results then conclude.
