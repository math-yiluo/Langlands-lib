# From measured pairs to agreement of original tests

Arthur, *A stable trace formula I*, §1, pp. 17, 19 and 21, describes
normalized orbital integrals, the ratios (1.4) and (1.6), and detection
of stable nullity by regular stable sums. The transfer sum on p. 64 of
§4 uses strongly ambient-regular rows. The Levi expansion in §10,
pp. 139–140, motivates comparing tests on a Levi by those rows.

`DistributionBasis.PathPair` fixes one regular stable class on the
common presentation. It supplies two full tests with joint archimedean
factors, a coherent choice of product lifts with a common measure ratio
and two regular transfer paths for the arrays of orbital integrals.
Their changes of normalization have equal total product. The vanishing
of the stable sum on the difference follows from `match_of_product` and
the measured stable sum formula.

`pathSpan` adds the stable kernel to the linear span of these differences.
The test pairs and their decompositions may depend on the regular class.
`pathSpan_le` uses regular normalization to show that this row annihilates
the whole submodule. `pathSpan_of_finitePairs` takes the inverse image of
the submodule under the difference of two linear maps. It suffices to
check membership on pure tensor pairs that match in every block.

`Approximation` specifies how to approach a remaining regular class
by the selected rows. Each test's weighted stable sum must be continuous
at the chosen point within the indicated subset. The weight at that point
must be nonzero. `Approximation.vanish` extends zero by continuity there
and cancels the weight. `null_of_paths` then applies the kernel criterion
to all regular stable classes. `OriginalTest.agree_of_paths` applies this
result to the difference of two pullbacks to a common presentation.

The existence of the two tensor changes, regular normalization, span
membership on the selected rows and approximation at the other rows
are hypotheses. The argument uses no matching equation at a point of
the Levi that fails ambient regularity.
