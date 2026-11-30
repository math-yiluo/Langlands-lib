# Cleanliness from vanishing at the boundary

The module `Langlands.Correspondence.Laumon.BoundaryVanishingClean` proves a general
criterion for the derived direct image along an open immersion to agree with extension by zero.
It works on the derived categories of module objects over a commutative condensed ring `Λ` on
the pro-étale sites.

## Statement

Take a quasi-compact open immersion `j : U ⟶ X`, a closed immersion `i : Z ⟶ X` whose image is
the complement of that of `j`, and a complex `K` on `U`.
`nonempty_rightDerivedLowerStar_iso_lowerShriek_of_isZero` says that if `Li^* (Rj_* K)` is zero,
then `Rj_* K ≅ j_! K`. Here `j_! K` is the derived lower shriek
`rightDerivedLowerShriekOfCompactification` attached to the trivial compactification
`Compactification.ofIsOpenImmersion j`, that is `U ⟶[j] X ⟶[𝟙] X`.

This is the derived form of the classical remark that `j_! K ⟶ Rj_* K` is an isomorphism
exactly when the stalks of `Rj_* K` on the boundary vanish. Laumon 1987, Lemme (1.4.3.1), p. 150,
uses it for the Kummer line.

## Proof

Write `M = Rj_* K`. The open–closed triangle
`Dj_! Lj^* M ⟶ M ⟶ Ri_* Li^* M ⟶`
(`AlgebraicGeometry.ProEtale.CondensedRing.exists_distTriang_openClosed_derived`) is
distinguished. By hypothesis its third object `Ri_* Li^* M` is zero, so its first map, the
counit of `Dj_! ⊣ Lj^*`, is an isomorphism `Dj_! Lj^* M ≅ M`. The counit `Lj^* Rj_* K ⟶ K` is
an isomorphism, since `Rj_*` is fully faithful for an open immersion
(`AlgebraicGeometry.ProEtale.CondensedRing.isIso_derivedUpperStarLowerStarAdjunction_counit_of_isOpenImmersion`).
Applying `Dj_!` gives `Dj_! Lj^* M ≅ Dj_! K`. Finally the lower shriek of the trivial
compactification is `Dj_!` followed by `R(𝟙_X)_*`, and `R(𝟙_X)_* ≅ 𝟭`
(`AlgebraicGeometry.ProEtale.CondensedRing.refinementDerivedLowerStarId`).
