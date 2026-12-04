# Transporters between compact Harris CM component charts

An arrow with ordinary finite-adelic element \(a\) sends the class with
finite coordinate \(g\) to the class with coordinate \(ga\). Suppose
the chosen target chart has finite coordinate \(g'\) and
\(ga=\gamma_f g'k\), with \(\gamma\in G(\mathbb Q)\) and \(k\) in
the target level. The transporter condition on the two levels
implies
\(\gamma^{-1}\Gamma(V,g)\gamma\subseteq\Gamma(U,g')\).
Membership follows by conjugating the finite-adelic stabilizer and
using that the multiplier is unchanged by conjugation. The map on
the rational Betti coefficients is \(\rho(\gamma)\), which
intertwines restriction along this subgroup homomorphism.

The real equation in `CMHarrisComponentTransportData` is
\(t=\gamma_\mathbb R t' s z\), with \(s\) unitary and \(z\)
a positive real scalar. It identifies conjugation between the rational
stabilizers with conjugation by \(s\) between the norm-one component
lattices. Left multiplication by \(s\) thus defines a map of component
quotients. The scalar \(z\) acts trivially on the symmetric domain, so
this map agrees with the actual transporter after projection to the
adelic level space.

`exists_cmHarrisComponentTransportData` uses the image of the source
base point in the target component atlas. Equality of double-quotient
classes produces \(\gamma\) and \(k\), and equality of real cosets
gives an element of the real stabilizer. The norm-one projection
of that stabilizer absorbs its compact part into \(s\). The positive
square root of its multiplier gives \(z\).

For the finite-adelic action on the complex quotients, see Harris–Taylor,
*The Geometry and Cohomology of Some Simple Shimura Varieties*, III.1,
pp. 91–92, and Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), p. 655.
