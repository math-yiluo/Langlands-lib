# Integrable envelopes for the modular opposite-chart measure

For a minimal parabolic pair, the contracting subgroup is the image
of the lifted nilradical exponential. Conjugation by split elements
carries each point of this subgroup to the identity in the limit.
Assume the lifted contracting parabolic is locally compact. Its modular
character is conjugation invariant and continuous, so its value on the
contracting subgroup is one.

The logarithm of the parabolic modular character on the lifted split
group is continuous and additive in the split coordinate. It defines
the continuous real-linear functional `coverSplitLogModularCharacter`.
In the opposite chart for the minimal pair, inverting the compact-first
factorization \(g=k a_X n\) gives the parabolic-first
factorization \(g^{-1}=(a_Xn)^{-1}k^{-1}\). The inverse modular
factor of \(g^{-1}\) equals the exponential of this linear functional
at \(X\). This identifies the chart density in
`coverOppositeChartDensity_eq_exp`. The split-coordinate
growth estimate gives polynomial growth of the density in the
opposite logarithmic norm.

For a finite Borel measure on the lifted maximal compact, the modular
chart measure is locally finite because its continuous density is
bounded near each point. It is positive on nonempty open sets when the
compact measure is, since the density is everywhere positive. With this
finiteness assumption, the unweighted chart measure integrates every
polynomial multiplied by a sufficiently high power of the opposite
weight. Absorbing the extra polynomial from the density gives the same
integrability for the modular chart measure in
`exists_integrable_pow_mul_coverOppositeCoordinateWeight_pow_modular`.

These are derived measure and growth estimates for the opposite-chart
integrals of Bernstein–Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, arXiv:0812.1684v3, Theorem 12.2, pp. 57–58.
