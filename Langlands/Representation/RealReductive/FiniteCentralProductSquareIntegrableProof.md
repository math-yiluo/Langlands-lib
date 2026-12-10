# Transferring square-integrable representations under a finite central product

For the covering and Haar product in `CompactCentreDerivedProductStatement`,
this comparison complements the restriction theorems of
`CompactCentreDerivedRestriction` by constructing the extension to the
quotient. It applies to all Hilbert space coefficients and uses only the
stated hypotheses on the abstract covering and measures.

On an irreducible unitary Hilbert representation, a central element
acts by a scalar by the unitary commutant theorem. The scalar lies in
the circle because its action preserves the norm of any nonzero vector.
Evaluating products at a nonzero vector shows that the scalars define a
character on a central subgroup.

On restriction to \(D\), the central factor \(T\) acts by scalars, so
every closed \(D\)-invariant subspace is \(G\)-invariant. In the reverse
direction, projection to \(T\) identifies the kernel of \(p\) with its
image because \(p\) is injective on \(D\). The inverse of the derived
scalar character extends from this image to \(T\). The lemma
`finiteCentralProductAction` descends a scalar twist that kills the kernel
through the quotient map. Joint continuity descends through the open
surjection \(p\times\operatorname{id}\). The original action is recovered
on \(D\), which gives irreducibility.

In both directions, the absolute value of a coefficient pulled back
to \(D\times T\) is the corresponding coefficient norm on \(D\)
composed with projection. The product measure projects to \(\nu\)
because the second measure has mass one. The two pushforward
identities give the equivalence of the \(L^2\) conditions.
