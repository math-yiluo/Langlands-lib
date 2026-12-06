# Ambient integrals for regular elliptic Harris orbital integrals

Let \(G_1\) be the Harris real slice \(|\nu|=1\), endowed with its supplied Haar
measure \(\mu\). For a real point \(\gamma\), the conjugation pullback of a test
function \(f\) to \(G_1\) is \(g\mapsto f(g^{-1}\gamma g)\). If that pullback has
compact support, the Weil integral formula expresses its ambient integral as
the orbital integral times the real slice centralizer's Haar mass.

The theorem `centralizerMass_mul_orbitalIntegral_eq_integral` first writes the
pullback using the normalized point and `orbitalTest`. The scalar taking the
normalized point back to \(\gamma\) is central. The centralizer fixes the
pullback under left translation, so the quotient average is the descended
orbital integrand multiplied by the centralizer mass. The supplied quotient
measure's Weil identity and linearity of the Bochner integral give the
equality. Smoothness of the test function supplies the continuity needed by
the Weil identity.

For a regular elliptic stable class, the real slice centralizers have the same
Haar mass as the compact-form centralizer at the supplied trace-density scale,
by `harrisRegularEllipticCentralizerVolume`. Under the compact support
hypothesis for each conjugation pullback,
`harrisRegularEllipticAmbientIntegral` therefore rewrites the stable sum
multiplied by that common mass as the finite sum of ambient integrals with
the original centralizer signs. This is a consequence of the Library's
`IsCompatible.integral_formula` and its regular centralizer volume comparison.
