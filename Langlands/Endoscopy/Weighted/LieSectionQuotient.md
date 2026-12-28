# Compatible quotient measures and stable sums

This module derives a transport rule for the orbital integral of a left
action from the quotient integral formula in `QuotientMeasureEquiv`.
It uses the conventions of `ActionOrbital` and `StableOrbit`.

Suppose $dt$ on $T$ is right invariant and preserved by every topological
group automorphism. Two topological group isomorphisms from $T$ to a
subgroup induce the same measure there, since they differ by such an
automorphism. This is `same_pushforward`.

Let $e:R\to S$ be a topological group isomorphism carrying the ambient
measure $dr$ to $ds$. Let an injection $f:X\to Y$ intertwine the actions
via $e$, send $x$ to $y$, and satisfy $u=v\circ f$. Then $e$ identifies
the stabilizers, so it gives a homeomorphism of the left quotients. The
lemma `ordinary` pushes a compatible measure on $R_x\backslash R$ along
this homeomorphism. `isCompatible_map_equiv` gives compatibility for the
transported measures. By `same_pushforward` the subgroup measure can be
computed using the specified isomorphism $T\to S_y$. The change of variables
for a measurable equivalence identifies the integrals because
$u(r^{-1}x)=v(e(r)^{-1}y)$. This uses the Library integral convention
without a separate convergence hypothesis.

In `liftSum` the target group $S$ is a Galois-fixed subgroup. The geometric
isotropy is commutative and closed. Given an identification of $T$ with
the rational stabilizer at the base point, `rationalStabilizerTransport`
gives the identification at each representative by conjugation. Apply
`ordinary` at each endpoint, using the inverse class bijection to select the
source measure. The resulting measures form an `IsNormalized` family by
the conjugation formula and closedness of the rational stabilizers. The
bijection reindexes the finite sum.
