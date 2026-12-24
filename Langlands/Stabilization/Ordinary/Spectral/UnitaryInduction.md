# Comparing the unitary and invariant recursions

Arthur, *A stable trace formula I*, pp. 100–101, 141 and 143–145, uses the
same proper classes at a fixed set of places in (7.12) and (10.14). In
`InvariantInduction.Diagram`, `Series` puts ordinary linear forms on the
level tests at every vertex and every nonnegative radius. The three
specializations use `InvariantTuple.atRadius`, `UnitaryTuple.unitary` and
`discreteAtLinear`. Thus the unitary inputs include the operator comparisons
and identifications of `UnitaryTuple`. Linearity of the discrete trace uses
the estimates for all tests of these levels.

`Series.residual` recursively subtracts the sum over proper classes, weighted
by the global coefficients, on representatives of transfer at the shifted
radii. `Series.stable` denotes this residual at a quasisplit vertex.
`Series.endoscopic` adds it back to the proper sum only there. Induction on
the rank identifies the invariant specialization with the original recursion
at `some t` and shows that subtraction commutes with the recursion. Given
orbital row comparisons and lower vanishing for the difference,
`Series.difference_match` expresses the subtraction in (10.19) as the weighted
sum of lower stable differences evaluated on any matching family.

For proposed values $e,s$ of the two expansions, `weighted_iff` reduces the
pair of identities to the following two conditions.

* The proper sum of the difference equals $e-\epsilon(G)s$, as in (10.20).
* For a quasisplit source, the ordinary weighted contribution equals $e$.

Indeed in the quasisplit case the endoscopic side equals the ordinary side,
and subtraction gives the stable identity. Otherwise only the proper sum
occurs. The ordinary difference is computed by `UnitaryTuple.weighted_eq`.
`induced_iff` gives the corresponding reduction for the unitary minus discrete
difference under `TraceAt`, using `UnitaryTuple.induced_eq`.

These are fixed-level reductions. Identifying the discrete recursion with the
adelic formula (7.11) requires compatibility of the two transfers and control
of classes outside the chosen level. No lower stability, identification of
the shifts, rearrangement of spectral integrals, or coefficient identity in
(10.21)–(10.22) is asserted here.
