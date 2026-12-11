# The polarization multiplier of relative Frobenius

Let \(A\) be an abelian scheme over a locally Noetherian, quasi-separated
scheme of characteristic \(p\). Write \(\phi=F_S^m\) and
\(f=F_{A/S}^m\colon A\to\phi^*A\). For a polarization \(\mu\) and dual
witnesses for \(A\) and \(\phi^*A\),
`DualWitness.relativeFrobenius_pullbackMap` proves the identity
\[
f^\vee\circ\phi^*(\mu)\circ f=p^m\mu .
\]
`DualWitness.RelativeFrobeniusPullbackMapStatement` expresses the equality
with the base change comparison specified by the dual witnesses.

`lineBundleMumford_dualPullback` identifies pullback of a Mumford map with
the Mumford map of the pulled-back line bundle. It compares the two
rigidified families using the Poincaré pullback isomorphism and the
compatibility of the Mumford bundle with pullback.

The cubic diagonal bundle of \(\mu\) has Mumford map \(6\mu\). The composition
of relative Frobenius with the projection \(\phi^*A\to A\) is absolute
Frobenius on \(A\), whose pullback on line bundles is the \(p^m\)-th tensor
power. Applying the Mumford map converts that tensor power to scalar
multiplication. Injectivity of multiplication by \(6\) on homomorphisms
of abelian schemes gives the stated equality.

This pullback identity supplies the relative Frobenius factor in the
multiplier of the Frobenius endomorphism of a virtual abelian variety in
Kottwitz, *Points on some Shimura varieties over finite fields*, JAMS 5
(1992), §§10 and 16.
