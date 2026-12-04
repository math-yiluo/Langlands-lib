# The two-row edge sequence on étale objects

Let \(S\) be a complex scheme locally of finite type and \(K\) a cochain
complex of sheaves of \(R\)-modules on \(S(\mathbf C)\), indexed by
\(\mathbf N\), with injective terms (`hinj`) and exact in every degree
\(i+2\) (`hex`). For each étale object \(U\) of \(S\), the functor
`sectionsOnEtaleObject S R U` of sections over \(U(\mathbf C)\) gives the
edge sequence `TwoDegreeResolution.edgeSequence` of \(K\):
\[
  R^{n+2}\Gamma_U(H^0K) \to H^{n+2}(\Gamma_U K) \to R^{n+1}\Gamma_U(H^1K).
\]

- `etaleObjectEdgeSequences S R K hinj hex n` is the functor from the
  opposite small étale site to short complexes of modules, with
  restriction maps given by `TwoDegreeResolution.edgeSequenceMap` for the
  restriction transformations `sectionsOnEtaleObjectMap`.
- `etaleObjectEdgeSequence S R K hinj hex n` is the same data as a short
  complex of presheaves. Its outer terms are, objectwise, the presheaves
  `derivedSectionsOnEtaleObjects S R (K.homology 0) (n + 2)` and
  `derivedSectionsOnEtaleObjects S R (K.homology 1) (n + 1)`.
- `effacedAtComplexPoints_of_etaleObjectEdgeRows`: if those two presheaves
  are effaced at complex points, so is the middle presheaf
  \(U \mapsto H^{n+2}(\Gamma_U K)\). This applies
  `effacedAtComplexPoints_of_pointwise_exact` with `edgeSequence_exact`.

This is the cohomological step of the induction in SGA 4, Exposé XI,
Lemme 4.5 (`sga4-1973-tome3-deligne-xvii-original-scan`, printed
pp. 75–77, PDF pp. 78–80), where the two rows are the direct images in
degrees zero and one of an elementary fibration.
