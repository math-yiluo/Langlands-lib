# Cancellation of the regular elliptic real centralizer mass

`RegularEllipticRealMassCancellationStatement` applies to a regular elliptic
real stable class and a continuous test with the stable orbital values in
`HasStableOrbitalValuesAt`. The sum of the ambient norm-one conjugacy
integrals over its ordinary representatives equals the coefficient trace at
the given real point.

The proof `regularEllipticRealMassCancellation` applies
`harrisRegularEllipticConjugacyAverage` to express each ambient integral as
an ordinary quotient orbital integral multiplied by its centralizer mass.
Regularity and ellipticity pass to the representatives by stable conjugacy.
The theorem `harrisRegularEllipticCentralizerVolume` identifies each
ordinary mass with the compact-form mass for the same stable class. Both
the ordinary centralizer signs and the compact-form sign are one by
regularity. The stable orbital value is therefore the coefficient trace
divided by the compact-form mass. Positivity of that mass gives the
cancellation.

This is the real-place cancellation used in comparing the regular terms
of Kottwitz's point-count and geometric formulas. It combines the
Library's real orbital-value condition with the regular elliptic
centralizer-volume and conjugacy-average identities. See Kottwitz,
*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
5 (1992), equations (19.2)–(19.5), pp. 441–442.
