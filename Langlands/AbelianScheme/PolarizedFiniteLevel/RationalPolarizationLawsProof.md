# Proof of the rational polarization laws

`rationalPolarizationLaws` proves `RationalPolarizationLawsStatement`. The two operations require different ways of clearing denominators.

## Addition

The tensor identity `lineBundleMumford_tensor` compares the two parameter maps into the dual through their Poincaré point classes. Writing $q$ for the bundle class divided by its restriction at the unit pulled back from the base, the class at $(x,y)$ is $(xy)^*q/(x^*q\,y^*q)$. This expression is multiplicative in the bundle class, and multiplication of point classes on the dual corresponds to addition of homomorphisms.

For an actual polarization $\mu$, the cubic diagonal bundle has Mumford map $6\mu$ by `lineBundleMumford_cubicDiagonal`. On each geometric fibre its ampleness follows from that of the Poincaré diagonal by taking the third tensor power. For two polarizations $\mu,\nu$ the tensor product of these cubic bundles thus has ample geometric fibres by `ampleTensor` and has Mumford map $6(\mu+\nu)$. The criterion `isPolarization_of_nsmul_mumford` proves that $\mu+\nu$ is a polarization. For rational polarizations with denominators $d,c$, scale their integral representatives by $c,d$ respectively using `DualWitness.isPolarization_of_positive_rational_multiple` and add. This gives denominator $cd$.

## Pullback

Choose integral representatives of $e,e^{-1}$ with both composite identities using `Rationalization.integralIsoData`. Rescaling each by its own denominator makes both denominators positive. The resulting map $h=r e$ and its dual are isogenies. Indeed, each occurs as the second factor of a positive multiplication map, using `dualIntegralInverseData` for the dual identity. Thus each is surjective, and `fieldSurjectiveEndomorphismIsogeny` applies over the algebraically closed field. The argument does not require the multipliers to be invertible in the field.

If $\lambda$ represents $n f$, then `isPolarization_integralDualPullbackHom` shows that $h^\vee\lambda h$ is a polarization. Rational linearity of the dual map and of composition identifies it with $rnr$ times the required rational pullback.
