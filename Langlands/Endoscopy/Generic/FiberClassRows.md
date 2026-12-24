# Norm classes in the small exponential chart

`FiberClassRowsStatement` assumes the geometric hypotheses of `FiberRowsStatement`. Thus $\iota:H\to G$ is a closed embedding fixed pointwise by $\theta$, with the group topologies, Haar measures, normalized first test $u$, tensor fiber identity with nonzero factor $\delta$ and exponential chart $e$ of `FiberChartStatement`. The faithful representation of $H$ in the units of the algebra implements the action on $X$ by conjugation. The continuous injection $i$ takes zero to zero and has skew image for a continuous involution fixing one and reversing products. The representation covers the isometries near one.

There is a common open neighborhood $U$ of zero in the chart source. Let $T$ be any normalized twisted transfer datum whose representatives form an `IsClassSystem` for a norm relation $N$. For a fixed index $\gamma$, assume that each $v\in U$ with $N(\gamma,\iota(e(v)))$ has $i(v)$ annihilated by a separable polynomial. For any complex scalar $c$ there is a measured Lie orbital row $R$ with an injection from its term indices to the representative indices for $\gamma$.

* Its image consists exactly of the classes meeting $\iota(e(U))$. For $v\in U$, the norm relation holds at $\iota(e(v))$ if and only if $v$ belongs to the $H$-orbit of exactly one row point.
* The point $x_n$ of each term lies in $U$. Its chart image $\iota(e(x_n))$ is twisted conjugate to the corresponding original representative $y_{j_n}$. The term has weight $c\,T.\mathrm{factor}(\gamma,y_{j_n})/\delta$.
* For a test $\varphi$ supported in $U$, let $D_j(\varphi)$ be the twisted orbital integral of `tensorLift e P u φ` at $y_j$ with the quotient measure of $T$. Then $D_{j_n}(\varphi)=\delta^{-1}I_n(\varphi)$ for the unweighted term integral $I_n$, and

$$R(\varphi)=c\sum_j T.\mathrm{factor}(\gamma,y_j)D_j(\varphi).$$

This internal consequence of `FiberRowsStatement` and `FiberChartStatement` uses `BaseChange.twistedOrbitalIntegral_map_conj` and the transport of the Weil formula to handle the original representatives. Transfer factors stay at these representatives, so the result requires no invariance assumption on the supplied factor function. The norm relation, its class system and the separability condition remain inputs.
