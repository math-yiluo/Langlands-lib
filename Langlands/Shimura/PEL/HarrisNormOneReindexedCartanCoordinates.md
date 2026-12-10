# Transport of Cartan coordinates to the Harris norm-one group

An equivalence of real-place index sets reindexes the signature-unitary group
and its skew matrix Lie algebra. The map
`harrisNormOneReindexedUnitaryInclusion` pulls the reindexed group back through
the multiplier-one chart and includes it into the norm-one group.
`harrisNormOneReindexedLieInclusion` applies inverse reindexing to the matrix
entries. It is injective, and the skew equation is preserved by
`harrisMatrixReindex_symm_skew`.

`HarrisNormOneReindexedExponentialStatement` says that these two inclusions
intertwine the matrix exponentials. The proof compares matrix realizations,
using `normOneMatrixRealization_exponential` and
`harrisUnitaryReindex_symm_exp_matrix`, and uses injectivity of the realization.
`harrisCartanParameterReindex` identifies the real coordinates indexed by
`Fin m` with the array of coordinates indexed by places and diagonal entries.
