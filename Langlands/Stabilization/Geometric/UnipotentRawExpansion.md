# Unipotent rows from unprojected expansions

This is the ordinary input for the return in `UnipotentLevelComparison`.
The underlying expansion is that of J. Arthur, *A measure on the unipotent
variety* (1985), Theorem 8.1, p. 1269 and the number field discussion on
p. 1273. For the splitting and the change of place set compare *A stable
trace formula I. General expansions*, §2, pp. 32–34. Here the splitting is
an input on ordinary orbital labels before imposing the central character.

`UnipotentRawExpansion W` specifies the ordered Levi indices and the two
finite sets of unipotent labels at each Levi, with test spaces, coefficients,
orbital integrals, unit integrals and induction matrices. The hypotheses are
agreement of the two expansions as distributions on each Levi, splitting
of the enlarged orbital integrals, and independence of the original diagonal
orbital integrals. These are tests before central projection. In particular
the independence input makes no assertion on the admissible Hecke subspace.
The ambient index is `G`, the indices below `G` are identified with the
proper Levi indices of the fixed-character expansion, and the weights on
this interval are the given Weyl orders.

`relation` applies `UnipotentReturnStatement` and decomposes the finite
interval $M\le G$ into $G$ and $M<G$. The full-group ratio is one by
nonvanishing. The proper sum is reindexed by the given equivalence, and
the weight identities turn its ratios into `W.ratio`.

`CoefficientCase.StableLevel.TestData` ties the same raw labels to ordinary
orbital lifts and their factorization at the enlarged set. It assumes the
elliptic vector evaluations in these measures, the support of original and
induced labels, and the identities for individual orbital measures on tensor
tests and on constant terms. The latter use an extra-place test on which
the indicated orbital integral is nonzero. With the identity part and
elliptic inputs, `TestData.rows` passes `relation` and these hypotheses to
`UnipotentTestReturnStatement`. It obtains `UnipotentFormulaAt` with the
required finiteness at every unipotent index, for the original elliptic
coefficient. No coefficient identity after central projection is assumed.
