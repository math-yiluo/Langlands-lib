# The Haar change of variables on the upper radical

The upper and lower nilradical determinants multiply to the relative twisted
discriminant \(D\). The opposite-nilradical weight identity in
`TwistedLocalDescent.DiscriminantWeight` gives
\(\lvert\det_F(\sigma-\operatorname{Ad}(d)^{-1}\mid\bar{\mathfrak u})\rvert_F^2
=\lvert D\rvert_F\delta_P(d)\).
Since \(D\ne 0\), the reciprocal absolute value of the upper determinant
is the absolute value of the lower determinant divided by \(\lvert D\rvert_F\).
Taking the nonnegative square root in the first identity yields
\(\lvert D\rvert_F^{-1/2}\delta_P(d)^{1/2}\) for this quotient.

The coordinate isomorphism `twoBlockRadicalCoordinates` pushes multiplicative
Haar on the radical to additive Haar on the matrix subspace. The linearization
`twoBlockRadicalCoordinates_twistedRadicalFibre` identifies the fibre map
with the upper operator, whose nonzero determinant makes it an automorphism.
`map_linearEquiv_residueAbsolute` computes the additive Haar scaling. Mapping
back by the inverse coordinates gives `map_twistedRadicalFibre`, the radical
Jacobian used in Henniart–Lemaire, Mém. SMF 124 (2011), II.4.5, formula (1).

At the Levi point \(x=a^{-1}d\sigma(a)\), the fibre map is the composite
\(\operatorname{Ad}(\sigma(a)^{-1})\circ\mathrm{fibre}_d\circ\operatorname{Ad}(a)\).
The proof transports `Langlands.AllField.glBlockModulusHaar` to the ambient
radical using `unipotentAmbientEquivContinuous`. The two conjugations contribute
reciprocal Haar multipliers because `leviModulus_leviAut` identifies the Levi
moduli of \(a\) and \(\sigma(a)\). Multiplicativity also gives
\(\delta_P(x)=\delta_P(d)\). Thus `map_twistedRadicalFibre_of_twistedConj` uses the
same discriminant factor at every point of the Levi twisted class.
