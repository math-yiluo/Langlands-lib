# Lie orbital rows for the twisted matching sum

`FiberRowsStatement` combines `FiberChartStatement` and `SkewOrbitClosedStatement` with the quotient measure conventions of `Tempered.OrbitTerm`. It concerns a fixed closed embedding $\iota:H\to G$ into the fixed points of $\theta$, with the two-sided Haar measures, topology, tensor fiber formula `TwistedFibers`, nonzero fiber factor $\delta$, mass-one first test $u$ and exponential chart $e$ of `FiberChartStatement`.

The faithful representation $\rho$ takes values in the units of a complete finite dimensional normed algebra $A$ over a proper nontrivially normed ultrametric field of characteristic zero. The continuous injection $i:X\to A$ realizes the action by conjugation, sends zero to zero and satisfies $\rho(e(v))=\exp(i(v))$ on the chart. Its values are skew for a continuous involution $\sigma$ fixing one and reversing multiplication. All units $g$ sufficiently near one with $\sigma(g)=g^{-1}$ lie in the image of $\rho$.

There is an open neighborhood $U$ of zero in the chart source, common to all normalized twisted transfer data $T$. Fix a stable index $\gamma$ and a list of distinct indices $j_n$ among its representatives. Suppose each listed representative is $y_n=\iota(e(\xi_n))$ with $\xi_n\in U$ and $i(\xi_n)$ annihilated by a separable polynomial. Every omitted class must miss $\iota(e(U))$ up to twisted conjugacy. Write $D_j(\varphi)$ for the twisted orbital integral of `tensorLift e P u φ` at the representative with index $j$, using the quotient measure of $T$.

For every common scalar $c$ there is an `OrbitRow` on $X$ whose terms have points $\xi_n$, weights $c\,T.\mathrm{factor}(\gamma,y_n)/\delta$ and unweighted integrals $I_n$. On tests supported in $U$ one has

$$D_{j_n}(\varphi)=\delta^{-1} I_n(\varphi),\qquad
  \mathrm{row}(\varphi)=c\sum_j T.\mathrm{factor}(\gamma,T.\mathrm{rep}(\gamma,j))D_j(\varphi).$$

The sum on the right runs over all indices, even when the list on the left is empty. This internal reduction constructs measured terms for the twisted side of the principal comparison. It assumes the choice of representatives and leaves the comparison of transfer factors with Lie weights separate.
