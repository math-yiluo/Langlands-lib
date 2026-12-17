# The interval expansion from inversion numerators

`HasIntervalJumps` concerns the singleton chart with $b>0$ slots. There
must be a gap threshold $A$ and a cluster size $0<\eta\le 1/2$ such
that for every ordered path with these parameters, the total residue sum
through the first $b-1$ singleton moves lies in the interval Gram span,
with the single-interval case subject to `HasCommonDatumClass`. This is a
condition on the sum over all joins. If the labels are distinct it holds
by `IsPathResidueSum.eq_zero`.

`IsInversionContinuation.expansion` derives the regular-plane expansion
for a fixed section and test function with $b>1$ from this jump condition
and a continuation with inversion numerators. Its proof uses the following
facts.

* For sufficiently large ordered gaps, `exists_gap_regularAt` and the
  continuation threshold give both initial integrability and agreement
  with the initial coefficients. Start the ordered path at such gaps.
  `exists_initialPlane_scale` and `groupedPlanePairing_eq_sum` identify
  the original averaged pairing with a scalar times this grouped entry.
* Completing the inversion numerators gives `HasDominantBounds`. On the
  imaginary plane every factor $s_i-s_j-1$ has modulus at least one, so
  `HasDominantBounds.cancel` removes all factors. The resulting polynomial
  bounds in plane coordinates and continuity imply integrability after
  weighting, and `groupedPlanePairing_zero_mem` puts this entry in the span.
* By `HasDominantBounds.path` the difference of the two entries is a
  total residue sum. Add it back and restore the scalar.

`HasHigherDatumContourExpansion.of_initialInversionProducts` applies this
calculation to the higher data using `HasInitialInversionProducts.continue`.
The initial product identities and the jump condition for repeated labels
remain hypotheses. The latter is required for every inversion continuation
of those coefficients and every smooth compactly supported test function.
