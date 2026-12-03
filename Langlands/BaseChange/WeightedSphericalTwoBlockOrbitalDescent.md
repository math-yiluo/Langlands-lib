# Determinant-weighted two-block spherical orbital descent

`WeightedSphericalTwoBlockOrbitalDescentAt` is the spherical two-block
orbital expansion at a block diagonal element in `GL_n(F)`, for a finite
extension `F` of `ℚ_p`. Its two blocks are regular semisimple with coprime
characteristic polynomials, and the ambient element is regular semisimple.
The continuous field character `κ` has trivial determinant pullback on
the ambient spherical compact subgroup and on the ambient and block
centralizers. The subgroup measures on the blocks give the ambient
centralizer measure up to a specified nonzero scalar `c`. All quotient
measures are compatible with the specified subgroup and ambient Haar
measures. The ambient group and each block use the Haar measure giving
their standard maximal compact subgroup volume one. The additive Haar
measure on the upper radical gives the set of rectangular matrices with
integral entries volume one. The normalized constant term is the radical
integral of `f` multiplied by the Levi half modulus. When this constant
term is a finite sum of products of spherical block functions, the
weighted orbital integral of `f` is the same sum of products of weighted
block orbital integrals multiplied by `ordinaryTwoBlockOrbitalFactor F h L c`.

The proof uses the actual quotient measures of
`integral_twoBlock_leviRadicalQuotientPoint`. The weighted orbit integrand
is continuous by the quotient topology. Its support is contained in the
support of the ordinary orbit integrand, which is compact by regular
semisimplicity. Right multiplication by an element of the spherical
compact subgroup preserves the integrand by bi-invariance of the test
and triviality of the weight on the subgroup. In parabolic coordinates,
the determinant of a conjugator is the product of its two block
determinants because the upper radical has determinant one. Hence the
weight can be taken out of the radical integral, where
`integral_upperRadical_conj_leviEmbedding` supplies the inverse Jacobian.
The constant term contributes the inverse half modulus. The product
quotient measure lets Fubini factor each remaining integral into the two
block integrals.

The integral of `f(g⁻¹ γ g) κ(det g)` on the left centralizer quotient
follows Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires* (1991), II.2, printed pp. 856–857, and Henniart–Herb,
*Automorphic induction for GL(n)* (1995), §3.4, printed pp. 140–141.
The ambient and radical normalizations use Waldspurger I.2–I.3, printed
pp. 853–854, and the spherical Haar convention agrees with Henniart–Herb
§3.5, printed pp. 140–141.

This proves the determinant-weighted parabolic integral step in
Waldspurger VIII.5, printed pp. 894–895, in the two-block coordinates.
The scalar is the one in the ordinary formula, with the factor `c⁻¹`
for the supplied centralizer measure. The finite constant term expansion
is an input to this module.
