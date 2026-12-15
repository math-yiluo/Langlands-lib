# Borel cutoff and truncation data for the general linear group of degree two

`borelTruncationIndex` is the empty finite subset of the simple roots for the standard family of $\mathrm{GL}_2$ over a number field. Its root set is empty by `borelTruncationIndex_roots`.

`exists_borelCutoffData` obtains a smooth relative dimension and its differential commutator from `exists_borelPlancherel`. The standard representation is a closed subgroup embedding since the underlying map of schemes is the identity. The uniqueness of the root `borelRoot` then gives `rankOneCutoffData` at the Borel index. This supplies a common choice of maximal compact subgroup and inducing data for the cutoff expansion and the compact-interval estimates for truncated pairings. The centre coordinates exist separately by `exists_centreChart`.

The conclusion leaves open both the comparison between characteristic and Arthur truncation and summation of the estimates over a basis.
