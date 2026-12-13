# Compact Cartans in the derived group

Let `R` realize a connected linear real reductive group, and let `t` be a
compact Cartan subalgebra. `derivedCompactCartan` takes its inverse image
under the Lie inclusion of the derived group. The derived projection maps
`t` to this inverse image because the central remainder belongs to `t`.
The two restricted maps are `derivedCompactInclusion` and
`derivedCompactProjection`. The projection is a left inverse, and addition
identifies the derived Cartan times the Lie centre with `t` by restriction
of the direct sum equivalence on the whole Lie algebra.

The inverse image is abelian and lies in the compact Lie algebra by the
common matrix realization. A vector normalizing it normalizes `t` after
inclusion, since brackets with the central remainder vanish. This proves
self-normalization and hence the compact Cartan assertion.

Every included derived vector belongs to the span of brackets, by the
projection formula. Invariance of the trace form therefore makes it
orthogonal to the centre. When testing the trace dual of a form pulled
back along the projection we can discard the central remainder. Both
realizations use the same ambient regular trace, so uniqueness identifies
the coroot vector with the inclusion of the derived coroot vector. Taking
the imaginary part proves the root pairing identity for arbitrary forms.

These are internal Lie algebra comparisons for the decomposition in
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1 and
proof of II.5.4, printed pp. 40–41.
