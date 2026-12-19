# Conjugacy orbits on a locally split cover

For a good element $y$ of the cover $E$ of $G=\mathrm{GL}_r(F)$, the centralizer
of $y$ is the inverse image of the centralizer of $p(y)$. The projection $p$
is continuous, open and surjective. Thus `leftQuotientHomeomorphOfOpenHom`
induces `kpGoodOrbitEquiv` between the spaces of conjugators
$E_y\backslash E$ and $G_{p(y)}\backslash G$.

`HasZeroKPNonellipticOrbits.vanishing` relates two conventions for vanishing
when the covering degree is nonzero. Assume vanishing on the first quotient
for compatible measures. For a regular nonelliptic projection, the commutation
condition on section lifts implies goodness since the kernel is central.
The ordinary centralizer is abelian. Every $n$th power in the covered
centralizer is central there by `pow_commute_of_commute_projection`, which
implies unimodularity. A compatible quotient measure therefore exists.

Push this nonzero measure along the homeomorphism. Right translation by $g$
downstairs corresponds to right translation by its section lift upstairs.
The pushforward is regular and invariant, so every nonzero regular invariant
measure downstairs is a positive multiple of it. The zero measure gives a
zero integral directly. On representatives, conjugation by any lift agrees
with conjugation by the section lift because their ratio is central. Change
of variables and scaling now give the claimed vanishing with the downstairs
measure used by `HasVanishingNonEllipticCoverOrbitalIntegrals`.
