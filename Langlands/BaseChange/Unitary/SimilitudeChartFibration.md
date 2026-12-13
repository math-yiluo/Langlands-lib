# Orbital measures for a multiplier chart

This construction derives the measure data of `ChartOrbitalDisintegration`
for the multiplier constraints arising in Kottwitz (1986), §4, pp. 249–250
and Clozel (1990), §6.1, pp. 282–285. It uses the two Weil projections in
`WeilFibreNormalization` and the integral formula of `WeilFibreKernel`.

Write $q:P\to D$ for the multiplier projection, $J$ for its kernel,
$T$ for the twisted centralizer of $x$ and $K$ for the compact open level.
For a lift $g$, `chartFibreEquiv` restricts conjugation by $g^{-1}$ to an
isomorphism from $T\cap J$, viewed inside $T$, to the stabilizer in $J$
of the twisted conjugate by $g$. This uses normality of $J$.

`exists_chartOrbitalDisintegration` assumes the topological group and
countability hypotheses for $P$ and $D$, continuity of the multiplier and
twisting homomorphisms, openness of $q(K)$ and closedness of $q(T)$. The
supplied Haar measures on $P$ and $T$ are two-sided and $K$ has mass one.

1. Normalize Haar on $D$ by $q(K)$ and on $q(T)$ by $q(K)\cap q(T)$.
   Use the projections from $P$ and $T$ to obtain measures on $J$ and
   $T\cap J$. Factoring the volume of $K$ gives volume one on $K\cap J$.
2. Push the intersection measure forward by `chartFibreEquiv`. Choose
   compatible quotient measures on each fibre and on the ambient and
   scalar quotients.
3. These choices satisfy `IsWeilFibration`, recorded by the predicate
   `ChartOrbitalDisintegration.IsFibration`. Choose representatives of the
   scalar quotient and apply `integral_formula_compact` to get the required
   absolute convergence and equality for compactly supported continuous tests.
