# Rational cosets of a twisted fixed locus

`RationalTwistedCosetsStatement` gives a group formulation of the two
changes of representatives in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, proof of Proposition 8.2.5, p. 145. It retains the original
rational group and the test on representatives of geometric cosets.

Let \(i:H\to G\), \(K\subset H\), \(U\subset G\) and \(\rho\) satisfy
`IsFrobeniusModel`. Suppose a group \(P\) acts on \(X\), and there is an
injection \(D:X\to G/U\) carrying a permutation \(\delta\) to the action
of \(\rho\). Assume that \(R(g)\) holds precisely when \([g]\) lies in the
image. Choose \(p\in P\) and \(j\in G\) such that \(D(px)=jD(x)\).

Then `HasRationalCosets` holds for this twist.

* For \(m\) with \(p\delta(m)=m\) there is a representative \(g\) of
  \(D(m)\) satisfying \(j\rho(g)=g\). Every other such representative
  equals \(g i(k)\) for a unique \(k\in K\).
* For any \(b\) with \(j\rho(b)=b\), the fixed locus is in bijection
  with `translatedLocus`, the cosets in \(H/K\) admitting a representative
  \(h\) with \(R(b i(h))\). This test is independent of the representative.
  The bijection sends \(m\) to \([h]\) exactly when \(D(m)=[b i(h)]\).
* If \(a\in P\) acts through \(t\in G\) under \(D\), and \(tb=b i(d)\)
  with \(d\in H\), then \(am=n\) for two points of the fixed locus exactly
  when left translation by \(d\) sends the first rational coset to the second.

The equation for \(b\) is conditional. In the cohomological application it
is supplied by neutrality of the image in the ambient first cohomology set.
