# A discrete trace comparison for rank two

`KPRankTwoLiftedTraceIdentityStatement` is a spectral input for the existence
of a lift. This module states the comparison and does not prove it.

Use the hypotheses on the number field, cover, measures, completions and
cuspidal realization $S$ of `KPRankTwoGlobalLiftExistenceStatement`. In
particular the twist is zero, the degree can be even, and $S$ is spherical
at infinity and metic at every finite place.

There is a finite set $V$ of finite places with the following property.
At each $v\in V$ supply a linear component of $S$ and a local lift
$\widetilde\tau_v$ for the topology of the adelic factor. Fix local Haar
measures and the admissibility proofs for these lifts. There is a family
of genuine discrete subspaces $X_i$ in the given quotient $L^2$, each of
which lifts to $S$ at every finite place outside $V$. At $v\in V$ there
are irreducible admissible local components $\pi_{iv}$ of $X_i$ in the
right translation isotypicity sense. For all tuples of Schwartz–Bruhat
functions on these local covers,

$$
 \sum_i \prod_{v\in V} \Theta_{\pi_{iv}}(f_v)
 = \prod_{v\in V} \Theta_{\widetilde\tau_v}(f_v).
$$

Both distributions at each place use the same measure. `HasSum` expresses
convergence over finite subsets of the index type. Repetitions count with
multiplicity. The assertion includes neither exhaustion of the discrete
spectrum nor a lift condition for $X_i$ at any place in $V$.

## Derivation of the formulation

The model is the cuspidal case of the display (*) on p. 181 in §5.3 of
Y. Z. Flicker, *Automorphic forms on covering groups of GL(2)*, Invent.
Math. 57 (1980), 119–182. It rewrites §4.3, identity (1), pp. 170–171,
after fixing unramified data outside an exceptional set, isolating the
linear representation and using local transfer (compare §5.0, Definition 1,
p. 172). The discrete sum there includes both cuspidal and residual terms.

This is a derived finite-place assertion. As in
`KPCuspidalLiftedTraceIdentityStatement`, the local character relation uses
`IsKPCharacterLift` and the unramified comparison outside $V$ must yield
actual local lifts. A proof must identify the local transfer with this
normalization, justify using any supplied local lifts, and account for
infinite-place factors and the central character when passing to unit
coefficients and arbitrary finite test functions. Flicker's §4.3 imposes
an orbital condition at an archimedean place. Simply omitting infinite
factors from that formula would not justify this assertion. The rank-two
form asks for one exceptional set and omits the closed span condition in
the general comparison. At twist zero Mezo's coprimality condition in the
general comparison restricts the degree to odd integers.
