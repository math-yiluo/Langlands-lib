# Stabilizer volumes and the two prescribed orbit masses

For the adelic unitary group on triples, `adelicFrameStabilizer` fixes the
diagonal frame chosen by `frameRepresentative` at a rational level. It is a
closed subgroup by continuity of evaluation. Its rational subgroup is the
preimage of the diagonal rational group, hence discrete. The orbit map acts
by inverse evaluation. It is constant on left stabilizer cosets and equality
of two values puts the quotient $y z^{-1}$ in the stabilizer.

`HasFiniteFrameStabilizerVolume` asks for a Haar measure on this subgroup
with a finite fundamental domain for its rational points. It prescribes no
normalization. In the division case with involution of the second kind and
invertible coefficient $a$, `IsNormalizedFrameFamily.exists_orbitMass`
turns this assumption into `HasFrameOrbitRectangle` for some real mass.
The normalized adelic fiber is nonzero and finite on compacts and gives
full measure to the orbit, by `adelic_ne_zero`, `finite_fiber` and
`ae_adelicFrameOrbit`. Finite domain mass implies right invariance of the
stabilizer Haar measure. Now `exists_normalized_orbitRectangle` rescales
it to satisfy the orbit identity. The real mass comes from the same domain
after rescaling.

`IsNormalizedFrameFamily.exists_unfolding` assumes finite domain mass for
the ambient rational subgroup and rectangle identities with specified
masses for levels $0$ and $a$. These are distinct because $a$ is a unit.
At all other levels finite stabilizer volume suffices by the preceding
argument. Choose the resulting mass function, use finite domain mass once
more to obtain right invariance and finiteness of the ambient domain, and
apply `isFrameUnfolding_unitary`. The result retains both specified values.
The arithmetic finiteness assumptions and the two prescribed rectangle
identities remain hypotheses.
