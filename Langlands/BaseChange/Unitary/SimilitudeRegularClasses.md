# Regular classes and the norm obstruction for unitary similitudes

The base field is a characteristic-zero nonarchimedean local field. Write
\(M\) for its quadratic coefficient algebra, \(L\) for the cyclic
unramified étale algebra in `UnramifiedSimilitudeDatum`, and \(*\) for the
adjoint of the prescribed antidiagonal Hermitian form.

## Regular class description

`UnramifiedSimilitudeRegularClassDescription` identifies the ambient matrix
commutants with \(M[\gamma]\) and its scalar extension, generated over the
upper coefficient algebra by \(\gamma_L\). Each is a product of fields.
The similitude centralizer consists of units of the commutant satisfying
the ambient multiplier equation.

An ordinary frame \(h\) with \(x=h\gamma h^{-1}\) gives the Gram parameter
\(a=h^*h\). The parameters are self-adjoint units of \(M[\gamma]\) realized
by such Gram matrices. Two parameters give rationally conjugate elements
exactly when \(a'=s\,t^*at\) with \(s\in F^\times\) and
\(t\in M[\gamma]^\times\).

For a twisted class, align the ordered norm of \(\delta\) with
\(h\gamma_Lh^{-1}\) and put \(b=h^{-1}\delta\sigma(h)\), \(a=h^*h\) and
\(c=\nu(\delta)\). The upper Gram must be realized, \(b\) lies in the upper
commutant, and its ordered cyclic norm is \(\gamma_L\). The multiplier
equations are \(b^*ab=c\,\sigma(a)\) and \(N_{L/F}(c)=\nu(\gamma)\).
The twisted parameter equivalence sends \((a,b,c)\) to
\((s\,t^*at,\ t^{-1}b\sigma(t),\ c\,s/\sigma(s))\) for \(s\in L^\times\)
and \(t\) a unit of the upper commutant. The statement covers every
ordinary stable representative and every member of the twisted norm fibre,
and gives finite representative families in the format used by
`RegularStableMatching`.

In the adjoint-fixed field factors, \(x^*x\) is the degree-two norm to the
fixed field. For a pair exchanged by the adjoint with transport
\(\tau\) from the second field to the first, the product is
\((x\,\tau(y),\ y\,\tau^{-1}(x))\). Any unit in the first field can be
prescribed in the output, with its partner determined by the transport.
The cyclic norm on the upper commutant multiplies the transported
\(\sigma^j\)-coordinates in each field factor.

These are matrix-coordinate forms of the ordinary and twisted class
descriptions in Kottwitz, *Rational conjugacy classes in reductive groups*,
Duke Math. J. 49 (1982), §3, pp. 788–789 and §5, pp. 804–806. The cyclic
product uses Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula* (1989), Chapter I, §1.3, pp. 8–9 and §5,
pp. 48–49.

## Elliptic norms and vanishing

`UnramifiedSimilitudeEllipticNormCriterion` uses ellipticity in the form
that no rational conjugate lies in a proper standard Levi. The cocentre has
coordinates \((d,c)\) with \(d\,\bar d=c^n\), and the projection is
\((\det,\nu)\). The norm on these coordinates is the cyclic product on
the determinant coordinate and \(N_{L/F}\) on the multiplier. As the
derived group of the similitude group is simply connected, this is the
cocentre version of Labesse's abelianized norm criterion.

`UnramifiedSimilitudeRegularNonNormVanishing` states that a character
trivial on cocentre norms is trivial on the integral cocentre points.
For a spherical Satake norm pair, multiplication by its pullback along
\((\det,\nu)\) fixes the base function. An elliptic regular element off
norms is detected by such a character. The ordinary stable sum vanishes
with volume-one ambient Haar measure and centralizer measures transported
from the regular centralizer. The sum uses the finite ordinary
representatives and the compatible quotient integrals of
`RegularStableMatching`.

The sources are Labesse, *Cohomologie, stabilisation et changement de base*,
Astérisque 257 (1999), Proposition 2.5.3, pp. 61–62, Lemme 3.7.1,
pp. 90–91, and Proposition 3.7.2 and its remark, p. 91. The unramified
character condition uses surjectivity of the norm on integral torus points.
[Numdam edition](https://numdam.org/item/AST_1999__257__R1_0/)
