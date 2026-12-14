# Cartan bounds for tempered characters and orbital density

`HasTemperedCartanGrowth` is the part of the tempered character basic
inequality used in integrating against spherical weights. For each regular
character function of an irreducible tempered representation with scalar
split action, it requires a nonnegative exponent \(b\) such that on every
θ-stable Cartan subgroup \(H\),
\[
  |D(s)|^{1/2}|\Theta(s)| \le C_H (1+\sigma(s))^b
\]
for regular \(s\) in the Cartan subgroup of the norm-one group. The constant
may depend on the Cartan. Here \(D\) is the Weyl discriminant and \(\sigma\)
is Cartan length.

For inner type, `hasTemperedCartanGrowth_of_innerType` uses the
restriction argument in `TemperedCharacterWeightComparisonProof` to deduce
this bound from `temperedCharacterBasicInequality` on the norm-one
group. This step even gives a common constant.

Assume the ambient group has connected real points. The split character is
continuous by evaluating the scalar action on a nonzero vector. In split
rank at most one, `temperedCharacterWeightIntegrable_of_connectedRealPoints_rankOne`
uses `invariantIntegralRegularityRankOne` and the rank-one spherical orbital
estimate of `CartanCharacterWeightFiniteCover`. The general version uses
`invariantIntegralRegularity` and `CartanSphericalOrbitalBound`. In each
case the finite Cartan cover provides one weight exponent for the group
integral by combining the orbital estimates with the polynomial bounds.

Finally `orbitalDensity_of_characterWeight_and_separation` uses the weight
estimate on groups with connected real points to get the order-zero trace
identity. This identity, the weight estimate, square integrability of a
sufficiently decaying spherical weight and discrete series coefficient
decay give the character pairing of S13.2. Applying the orbital density
reduction to decay, this pairing and tempered orbital separation yields
S13.4. The discrete series and the representations testing separation have
independent universe parameters.

In particular `orbitalDensityRankOne_of_separation` and
`orbitalDensity_of_separation` take only the corresponding form of S14.9
as input. The first uses the rank-one weight argument.

For the character bound see Wallach, *Real Reductive Groups I* (1988),
§8.5.3, printed p. 314, and Theorem 8.6.1 and Corollary 8.6.3, printed
pp. 320–322. The orbital estimates use §§7.4.6 and 7.4.8–10, printed
pp. 247–250. Harish-Chandra, *Discrete series for semisimple Lie groups II*
(1966), Theorems 5 and 7, printed pp. 32 and 38–39, and Lemma 65 with
Corollary 1, printed p. 77, give the corresponding semisimple estimates.
For the separation input see Arthur, *Harmonic analysis of invariant
distributions* (1978), Theorem 2 and Corollary (a), printed p. 388.
