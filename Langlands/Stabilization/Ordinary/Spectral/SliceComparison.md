# Summing the two spectral comparisons at a fixed radius

Arthur, *A stable trace formula III*, §9, p. 129, passes from (9.1) and
(9.2) to two sums over infinitesimal characters with fixed imaginary norm.
`Parameters.differenceSliceAt` evaluates the endoscopic slice minus the
ordinary slice at an extended finite-place test. Under the estimate on
that test, `differenceSliceAt_eq` identifies the ordinary summand with
`DiscretePowers.slice`. For a quasisplit group, `stableSliceAt` evaluates
the recursively defined subtraction at the same test.

## Radius support

`Parameters.Radii` gives the radius on each parameter space. On the
support of the ordinary discrete expansion it must agree with the radius
of the canonical infinitesimal character. On a proper link, a parameter at
auxiliary radius `t + shift` must project to one at radius `t` for
nonnegative `t`. This is the compatibility used here from the norm
convention of *A stable trace formula I*, §7, pp. 100–101. The structure
does not identify the maps or the shift with those of archimedean transfer.

`trace_zero` uses the support condition to exclude ordinary terms at any
other radius. To prove `residual_zero`, induct on rank. For a source label
outside the indicated radius, the translation law excludes all labels in
its inverse image at the shifted radius. By induction every auxiliary
subtraction in that fibre vanishes. `auxiliarySlice_hasSum` gives zero for
the grouped term, so the entire proper sum vanishes. The recursion now
gives zero for the source subtraction.

## Consequences of the individual identities

`hasSum_difference` and `hasSum_stable` prove the two sums after (9.2).
The first subtracts the sums for the endoscopic and ordinary expressions.
In the quasisplit case the difference cancels identically. Otherwise its
support follows from the recursion and the preceding vanishing results.
The second sum is the decomposition of the quasisplit residual. Both sums
can therefore be restricted to the subtype of parameters at radius `t`.
The summation itself holds on all tests. `difference_eq_zero` and
`stable_eq_zero` apply uniqueness when each term vanishes.

`lowerNull_of_comparison` uses the second implication on the target tensors
with vanishing selected orbital rows, at the respective translated radii.
`weighted_of_comparison` uses the first implication on refinements containing
an arbitrary fixed finite set of places. `Diagram.weighted_iff_levels` then
gives the sum over elliptic classes for every projected adelic test under
the hypotheses on the principal class. The evaluations use the transfer
representatives fixed by the diagram. The separate lower nullity criterion
allows their evaluation on matched tensors by `Diagram.transferred_match`.

These are implications from the individual comparisons. They do not prove
(9.1), (9.2), the geometric interpretation of the selected orbital kernels,
or the realization and support assumptions on the diagram.
