# Integral Jordan factors in a central translate

`StableJordanSupportStatement` is the integrality step at the beginning
of the proof in J.-L. Waldspurger, *L'endoscopie tordue n'est pas si tordue.
Intégrales orbitales* (2006), §5.4, p. 61, using §5.2(1)–(2).

Let $H$ be connected reductive over a characteristic zero nonarchimedean
local field $F$ of residue characteristic $p$, with reductive model $M$.
Here $F$ is in `Type`. Write $K^{nr}$ for the image on geometric points
of the integral subgroup over the maximal unramified extension. Suppose
$\gamma=\epsilon u\in K^{nr}$ with commuting factors, $\epsilon$ of
finite order prime to $p$ and $u^{p^n}\to 1$ in the topology of points
over the separable closure. Assume $\sigma\gamma=z_\sigma\gamma$ for
every absolute Galois element, with $z_\sigma$ central and all $z_\sigma$
killed by one positive integer prime to $p$.

Then $\epsilon\in K^{nr}$ and $\sigma\epsilon=z_\sigma\epsilon$.
Moreover $u$ is the image of a topologically unipotent point of
$M(\mathcal O_F)$. No regularity assumption is needed for this step.

The formulation takes the commuting decomposition as input, so it applies
also to conjugated factors. The common exponent makes the corresponding
power of $\gamma$ rational and integral. The closed subgroup criterion
for the unipotent factor applies to the compact image of $M(\mathcal O_F)$.
This gives a way to deduce the support assertion without a closedness
assumption on $K^{nr}$ in the geometric group.
