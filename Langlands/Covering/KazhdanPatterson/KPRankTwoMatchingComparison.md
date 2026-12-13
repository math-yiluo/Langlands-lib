# The linear cuspidal term on matching tests in rank two

`KPRankTwoMatchingComparisonStatement` uses the number field, even degree,
rank-two cover of twist zero, topology, coefficient character, completion
identifications and quotient measure from the
[spherical comparison](KPRankTwoEvenSphericalComparison.md). The linear
cuspidal realization $S$ is trivial on the split centre, spherical at infinity
and metic at every finite place.

For every sufficiently large finite set $V$ of finite places, supply
irreducible admissible linear components $\tau_v$ of $S$ for $v\in V$,
compatible local splitting topologies on the cover, and covering Haar
measures $\tilde\mu_v$. There is no input of local character lifts at $V$.
The conclusion supplies linear Haar measures $\mu_v$ and a family of
genuine discrete subspaces $X_i$ of the specified quotient $L^2$. Each
$X_i$ lifts to $S$ at every finite place outside $V$. At $v\in V$ it is
isotypic for an irreducible admissible $\pi_{iv}$ of the local cover.
There are complex coefficients $a_i$ and a nonzero complex number $b$
such that for all tuples of [matching tests](KPRankTwoLocalMatching.md)

$$
 \sum_i a_i\prod_{v\in V}\Theta_{\pi_{iv},\tilde\mu_v}(\tilde f_v)
 = b\prod_{v\in V}\Theta_{\tau_v,\mu_v}(f_v).
$$

Convergence is unconditional (`HasSum`). The coefficients are fixed before
choosing the tests. The $a_i$ need neither coincide nor be positive. The
family need not exhaust the discrete spectrum.

## Origin and scope

The model is Y. Z. Flicker, *Automorphic forms on covering groups of
GL(2)*, Invent. Math. 57 (1980), §4.3, pp. 170–171, §5.0, p. 172, and
§5.3, display (*) on p. 181. After separating the spherical eigenvalues
outside a finite set and using linear strong multiplicity one, keep the
linear trace on the right, before replacing it by a product of local lifts.
Fixing tests at the infinite places would absorb their traces and any
measure constants into $a_i,b$. This formulation requires that the surviving
linear term have nonzero coefficient. In a proof by that method the
infinite-place tests must satisfy the orbital constraint of §4.3 and detect
the given representation. In particular no splitting at real places is
assumed for the double cover.

This is a derived analytic input. It uses full-group compactly supported
tests with coefficient projection, and `IsKPFinitePlaceGlobalLift` at the
outside places. A derivation from the source must also justify the central
character and star conventions, the interpretation of unramified matching
as local lifting, the realization in the actual quotient and the asserted
convergence. This module states the comparison and does not prove it.
