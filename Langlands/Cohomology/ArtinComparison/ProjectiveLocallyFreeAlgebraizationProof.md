# Proof of projective GAGA for vector bundles on reduced projective complex schemes

Module `Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraizationProof`, namespace
`Langlands.Cohomology.ArtinComparison`.

```lean
theorem projectiveAnalyticLocallyFreeAlgebraization :
    ProjectiveAnalyticLocallyFreeAlgebraizationStatement
```

`ProjectiveAnalyticLocallyFreeAlgebraizationStatement` (module
`Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraization`) says: for every
`X : Over (Spec (.of ℂ))` with `X.left` reduced and `X.hom` H-projective
(`IsProjectiveMorphism X.hom`), and every finite locally free sheaf of modules `M`
(`IsFiniteLocallyFreeModule`) over the holomorphic functions `complexHolomorphicRings X` on the
complex points `X(ℂ)`, there is a coherent `𝒪_X`-module `F` (`F.IsCoherent`) with
`(complexModuleAnalytification X).obj F ≅ M`. This is the existence part of J.-P. Serre,
*Géométrie algébrique et géométrie analytique*, n° 12, Théorème 3, for analytic sheaves that are
locally free of finite rank.

## Proof

The theorem applies three published results; it adds no new argument.

- `projectiveAnalyticLocallyFreeAlgebraizationReduction` (module
  `ProjectiveLocallyFreeAlgebraizationReduction`) proves
  `ProjectiveAnalyticLocallyFreeAlgebraizationReductionStatement`: the target follows from
  `ProjectiveAnalyticLocallyFreeQuotientStatement` and
  `ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement`. It is Serre's argument of n° 17:
  `M` is a quotient `p` of the analytification of a finite locally free `E`; `kernel p ⊞ M` is a
  quotient of the analytification of a finite locally free `E'`; the composite map between the
  two analytifications is algebraic, `an φ` with `φ : E' ⟶ E`; and `M` is the analytification of
  the coherent module `cokernel φ`, since analytification preserves cokernels.
- `projectiveAnalyticLocallyFreeQuotient` (module `ProjectiveLocallyFreeQuotientProof`) proves
  `ProjectiveAnalyticLocallyFreeQuotientStatement`, the analytic Theorem A: every finite locally
  free analytic module on `X(ℂ)` is a quotient of the analytification of a finite locally free
  `𝒪_X`-module (Serre, n° 16, Lemme 8, and n° 15).
- `projectiveAnalyticLocallyFreeHomAlgebraizationReduction` (module
  `ProjectiveLocallyFreeHomAlgebraizationReduction`) proves
  `ProjectiveAnalyticLocallyFreeHomAlgebraizationReductionStatement`: the degree-zero
  direct-image comparison `ProjectiveModuleDirectImageComparisonStatement` implies
  `ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement`, that every morphism between the
  analytifications of finite locally free `𝒪_X`-modules is the analytification of an algebraic
  morphism (Serre, n° 12, Théorème 2, proved in n° 14 from Théorème 1). The comparison itself is
  `projectiveModuleDirectImageComparison` (module `ProjectiveModuleDirectImageComparisonProof`;
  SGA 1, Exposé XII, Théorème 4.2, in degree zero).

The proof term is

```lean
projectiveAnalyticLocallyFreeAlgebraizationReduction
  projectiveAnalyticLocallyFreeQuotient
  (projectiveAnalyticLocallyFreeHomAlgebraizationReduction
    projectiveModuleDirectImageComparison)
```

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## References

- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  1–42, literature ID `serre-1956-gaga`: n° 12, Théorèmes 1–3 (printed pp. 19–20); n° 14 (printed
  pp. 22–23); n° 15–17 (printed pp. 23–27). Printed page `p` is PDF page `p + 1`.
- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII,
  Théorème 4.2 (printed p. 248, PDF p. 264), literature ID `sga1-arxiv-math-0206203v2`.
