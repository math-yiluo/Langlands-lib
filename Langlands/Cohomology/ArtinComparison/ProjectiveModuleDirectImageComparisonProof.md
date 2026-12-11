# Proof of the degree-zero direct-image comparison for projective morphisms

`projectiveModuleDirectImageComparison` proves `ProjectiveModuleDirectImageComparisonStatement`.
Let `X` and `Y` be reduced `ℂ`-schemes locally of finite type, `f : X ⟶ Y` a morphism over
`Spec ℂ` whose underlying morphism is projective in the sense of `IsProjectiveMorphism` (a closed
immersion into some `ℙⁿ_Y` followed by the projection), and `F` a coherent module on `X`. Then
`(complexModuleDirectImageComparison f).app F`, from the analytification of the algebraic direct
image `f_* F` to the direct image along `X(ℂ) ⟶ Y(ℂ)` of the analytification of `F`, is an
isomorphism. This is degree zero of SGA 1, Exposé XII, Théorème 4.2, for projective morphisms;
for `Y` a point it is the degree-zero case of J.-P. Serre, *Géométrie algébrique et géométrie
analytique*, n° 12, Théorème 1.

## Proof

The theorem composes three results, following the route of SGA 1, Exposé XII, 4.2: first the
closed immersion, then the projection from projective space.

- `projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace` (module
  `ProjectiveModuleDirectImageComparisonReduction`) derives the statement from
  `ClosedImmersionModuleDirectImageComparisonStatement` and
  `ProjectiveSpaceModuleDirectImageComparisonStatement`. It writes `f` as `i ≫ π` with
  `i : X ⟶ ℙⁿ_Y` a closed immersion over `Spec ℂ` and `π` the projection. The comparison for
  `i` at `F` and the comparison for `π` at the coherent module `i_* F`
  (`isCoherent_pushforward_of_isClosedImmersion`) give the comparison for `f` at `F` by
  `isIso_complexModuleDirectImageComparison_comp_app` (module
  `ComplexModuleDirectImageComposition`).
- `closedImmersionModuleDirectImageComparison` (module
  `ClosedImmersionModuleDirectImageComparisonProof`) proves the closed-immersion case, from the
  analytic Nullstellensatz `closedImmersionVanishingGerms`.
- `projectiveSpaceModuleDirectImageComparison` (module
  `ProjectiveSpaceModuleDirectImageComparisonProof`) proves the case of the projection
  `ℙⁿ_Y ⟶ Y` over a reduced base locally of finite type.

The proof term is
`projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace
closedImmersionModuleDirectImageComparison projectiveSpaceModuleDirectImageComparison`.

## References

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème 4.2 (printed p. 248, PDF p. 264). Literature ID `sga1-arxiv-math-0206203v2`.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  1–42. Literature ID `serre-1956-gaga`.
