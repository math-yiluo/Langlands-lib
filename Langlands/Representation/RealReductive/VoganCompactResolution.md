# Exactness and the compact relative resolution

`compactExact_succ` proves exactness at every positive degree of the
compact relative complex. The proof uses the following linear argument,
derived here to exploit `CompactJet.eq_top_of_shiftClosed`.

Let $B\subseteq Z\subseteq V$ be boundaries and cycles. Suppose $D$ maps
$Z$ into $B$, and the only subspace containing $x$ whenever it contains
$(D-r)x$ for any positive integer $r$ is $V$ itself. Consider the set of
vectors killed by some endomorphism $f$ satisfying both conditions below.

* It commutes with all endomorphisms commuting with $D$.
* It acts as the identity on cycles modulo boundaries.

Such endomorphisms preserve cycles and are closed under composition.
They commute with one another, since each commutes with $D$.
Hence the set of vectors is a subspace, using the product of the two
witnesses for a sum. If $f$ kills $(D-r)x$, then $f(1-r^{-1}D)$ kills
$x$ and satisfies the same two conditions. Thus every vector has a
witness. On a cycle $x$, the relation $f(x)-x\in B$ now gives $x\in B$.

For compact relative chains take $D=E(1)$. The boundary squares to zero,
so $B\subseteq Z$. The insertion formula for $E(1)$ maps cycles to
boundaries, and the filtration argument gives the asserted property of
positive shifts. This proves $Z=B$.

`compactResolution` combines this result with exactness at degree zero,
surjectivity of the augmentation, projectivity of the terms and their
universal property for compact cochains. Consequently
`HasThetaStableData.refined_of_bottom_existence` reduces refinement for
`coveredFamily` to existence of a compact bottom for each fine label,
by applying `refined_of_compactResolution`.
