# The two inductions in the co-tempered scalar reduction

`SwapAssemblyStatement` isolates the factorization, normalization and
swap fields in `ScalarModels` and `StarLocalModels`. It is a conditional
reduction for AGIKMS §§6.2–6.5. The same local system supplies the packet
table, the operators and the transfer on both sides of the comparison.

## Data on parabolics

Fix an assigned Aubert family, packet coordinates and charts, and common
field representatives of blocks. Assume the packet and tempered inputs,
the second endoscopic character relation for co-tempered parameters on the
given group, and `StandardRange`. The hypotheses also include the results
listed in `SwapAssemblyLemmas`, the two general linear group statements on
equal exponents and co-tempered rows, and `ChartAnalysis` for the given
charts. The last hypothesis supplies the analytic comparisons for merging
blocks and inducing in stages.

`SwapAnalysis` requires compatible Weil coordinates at all group indices,
agreement of the quadratic and Weil extensions on whether they are trivial,
the character formula for conjugate duality, and closure under exchange of
the two special linear factors. For a permutation implementing that
exchange, the family must use the induced maps on component generators.
The signed product and unpaired operator laws are required at the
co-tempered parabolics.

For every pair of presentations related by this exchange, including
agreement of the residual key, `SwapComparison` requires comparison of
whole inductions at the assigned residual occurrences. This can use a
finite-length action or terminal functors depending on the occurrence.
At a one-block parabolic it also requires the signed operator data on
the tempered side and the ordinary or two-support pieces of the Aubert
comparison. `AubertModel.Descent` permits a surjective restriction,
equivariance at an outside representative of an index-two subgroup,
or the component equation for a terminal functor, always with stability
under retracts.

## Conclusion

The charts factor, and at each co-tempered presentation in range the
operator action is normalized and satisfies the residual scalar condition.
There is a single swapped presentation with the required component maps
and images for **all** splittings of the tempered induction. When there
is one block, this same choice verifies `SwapGeometry.Reflection`.
The assertion leaves the analytic data above as hypotheses and does
not assert the scalar equation on the distinguished summand.
