# Reduction of refined standard induction

For a group with connected real points and Vogan cuspidal data,
`CuspidalInductionStages.temperedSummands` chooses a decomposition of the
intermediate induction on the full Levi. Its existence follows from
`CuspidalInductionStages.nonempty_summands`.

`refinedStandardInduction_of_comparison` proves
`RefinedStandardInductionStatement` assuming three results.

* `VoganCuspidalComparisonStatement` identifies the canonical modules of the
  full induction and the inductions of the intermediate summands with a
  refined standard decomposition.
* `DiscreteSeriesInductionFineConstituentsStatement` supplies fine inducing
  data for constituents of imaginary discrete-series inductions. It is used
  at representation universe $\max(v,w)$ so it applies on the full Levi.
* `ImaginaryCuspidalDisjointnessStatement` gives compact conjugacy of
  imaginary cuspidal data in the presence of a common irreducible source.

For existence take `ParabolicPair.cuspidalStages`. Given any stages, choose
`temperedSummands` as above. The unique irreducible subrepresentation for
each negative-chamber induction follows from `unique_subrepresentation` and
inner type. Use `inStages_equivalent` and `exists_induced_embeddings` for the
Hilbert comparison and orthogonal sum. For a matching character use the first
hypothesis with the identity on the index set. The canonical modules are
Harish-Chandra models by `isHarishChandraModel_hilbertPairModule`. Apply
`exists_fine_of_constituents` to the second hypothesis to obtain each fine
presentation. Finally, for arbitrary stages and summands on both sides,
`conjugate_of_imaginary_disjointness` applies the third hypothesis after
deformation to imaginary exponents.
