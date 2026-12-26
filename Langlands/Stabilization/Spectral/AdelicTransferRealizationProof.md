# Summing transfer on fibres of the infinitesimal map

`adelicTransferRealization` proves `AdelicTransferRealizationStatement`,
the realization step of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, volume II, X.5.7, p. 1216. It uses the local inputs
described in `AdelicTransferRealization` and the support bounds proved by
`adelicTransferBounds`.

Fix a matching pair of tests at $V$ and a target infinitesimal character
$\nu$. The proof treats both the whole infinitesimal part and its spherical
projection by a common calculation. For the latter, a target index with
nonzero local coefficient has label $c^V$ exactly when the source spherical
label transfers to $c^V$, by the two uniqueness results for spherical
labels. For the former, keep all spherical labels.

If the character at a target index is nonzero on the test, the integrated
operator is nonzero. The unit factors give an outside fixed vector. Hence
coherence identifies the block coefficient there with the row at $V$.
The label condition selects the source fibre over $\nu$. Multiplication by
the character value now gives the identity for each summand, also valid
when the character vanishes.

Choose global types of the test and restrict them to the displayed compact.
`Controls.finite_incidence` gives finite support for the terms indexed by
$((\nu',c'^V),i)$ over the fibre. Thus the sum over target indices $i$ may
be taken first. Apply the local trace identity for each source part. This
gives the formula for the spherical projection. With all spherical labels
retained, `adelicUnitSum` evaluates the inner sum on the matching test.

Finally choose an admissible level and a match for each test. Sum the
absolutely convergent source trace by fibres of `dest`, using
`HasSum.tsum_fiberwise`. The fibre calculation identifies these sums with
the target infinitesimal traces, and `adelicTransferTrace` identifies the
total with X.5.7 (1). Summability of a complex family implies summability of
its norms. Together with the support bounds this proves semi-finiteness.
The argument never requires absolute convergence of the family indexed by
all pairs of source labels.
