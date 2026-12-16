# Singleton shifts inside the ordered chamber

`IsOrderedPath` combines `IsSingletonPath` with strict decrease of the real
centres at every level, including the cluster. It is a refinement of the
geometric construction of `exists_admissibleCentres`. For each pair $i<h$,
the integral level at $i$ is at least that at $h$, and the small offset
subtracted at $i$ is strictly smaller. Subtracting the common mean preserves
the inequality. This gives `exists_orderedAdmissibleCentres`.

In `exists_orderedPath`, first increase the gap bound to dominate every
interval length and decrease the cluster bound to at most $1/2$. This
provides all the hypotheses of `IsSingletonSegment` at the movable
singletons, while preserving the requested admissibility bounds.
`IsOrderedPath.strictAnti_segment` preserves strict decrease along the
segment between any two levels by taking convex combinations. On the
closing segment to the origin, `IsOrderedPath.closing` gives weak decrease
and the same bound on the diameter of the cluster, by convexity.

For a cuspidal datum with split-centre-trivial inducing representations and
block continuations, `exists_orderedInitialPath` places level $b-1$ of such
a path in the Gram convergence cone. As in `exists_initialPath`, use the
larger of the thresholds for integrability and agreement of the continued
block sum with the initial kernels. `exists_gap_regularAt` supplies a
sufficient gap, and every ordered pair at this level meets it since at most
one slot lies outside the prefix. The integral identity from
`exists_initialPlane_scale` gives one positive Haar factor for all smooth
compactly supported profiles. The ordering allows one to distinguish the
strict interior used in the singleton shifts from the boundary reached on
the final segment.
