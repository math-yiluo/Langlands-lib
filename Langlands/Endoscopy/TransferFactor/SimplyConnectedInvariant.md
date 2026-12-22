# Lifting transporter classes for simply connected groups

For a simply connected semisimple group $G$, this module derives the converse
of `IsInvariantClass.toTorus` for the relative invariant of Langlands and
Shelstad, *On the definition of transfer factors*, §3.4.

Let $\pi$ be the composite from the simply connected cover of the derived
group to $G$. By `semisimplePerfect` the identity of $G$ presents the derived
subgroup. The uniqueness isomorphism for such presentations identifies the
chosen derived inclusion with an isomorphism. Thus $\pi$ is a central isogeny
with semisimple source. By simple connectedness of $G$ it is an isomorphism.
`scProjectionIso` pulls back this isomorphism along the chosen torus inclusion,
identifying the full preimage torus with $T$.

For a transporter $g$ from the torus point to the ambient point, apply the
inverse of $\pi$ to $g^{-1}$ and apply the inverse of the torus projection to
the cocycle representing its class. The resulting cocycle remains locally
constant. Its image in the cover has the required formula because projection
along $\pi$ is injective on geometric points, respects Galois action and
commutes with the torus maps. Projecting the lifted cocycle returns the
original representative pointwise. This proves the forward direction of
`isTorusTransporterClass_iff_exists_invariantClass`. The reverse is the
projection theorem in `TorusTransporter`.
