# Weyl integrands for compact Jacquet restriction

Let \(t\) be a regular point in the slope chamber of an ambient torus,
and let \(m\) be its block tuple. Use arbitrary ambient Haar measure
and the Levi Haar measure `orbitalDescentLeviHaar`, which gives the
product of the block maximal compact subgroups volume one. The quotient
measures are compatible with these group measures and with a common
centralizer Haar measure under the Levi embedding. The Levi quotient
measure maps to the product of the block quotient measures.
Assume the two character functions give the local values of the
intertwiner and its endomorphism on the normalized Jacquet module on
their respective regular loci.

`compactJacquetWeylIntegrands` compares the ordinary Weyl integrands for
the test times the ambient character and for its determinant-weighted
constant term times the Jacquet character. The ambient integrand equals
the Levi integrand at the block coordinates of \(t\), multiplied by the
ambient Haar volume of the standard maximal compact subgroup. Both
integrands include the reciprocal Levi Weyl order.

The proof uses equality of the centralizers at regular torus points to
identify the fixed quotients with the quotients at \(t\) and \(m\).
Character covariance pulls each character value out of the ordinary
orbital integral and introduces the determinant weight. If the weight
is nontrivial on the centralizer, the character value and its product
with the test vanish along the orbit. A splitting field supplies the
ordered block diagonalization. `kappaJacquetChamberWeyl` then compares the
two weighted orbital expressions. The measure-preserving Levi quotient
chart changes the final orbit integral to product coordinates.

The comparison uses the cancellation of the parabolic modulus in the
proof of Proposition 2.1 of Clozel, *The fundamental lemma for stable
base change*, §2.1, pp. 261–262, in the determinant-weighted form of
`kappaJacquetChamberWeyl`.
