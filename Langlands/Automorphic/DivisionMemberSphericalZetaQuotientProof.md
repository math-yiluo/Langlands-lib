# Zeta quotients of spherical local components

`divisionMemberSphericalZetaQuotient` proves `DivisionMemberSphericalZetaQuotientStatement`.
For two irreducible summands having the same spherical Hecke character at the split finite
place, the proof compares any two continued zeta pairs with nonzero direct terms for the
same additive character and additive Haar measure. It also proves that the first dual
continuation is nonzero.

## Identification of the local models

`exists_finite_factor` and `finitePlaceFactorOccurrence` supply an irreducible admissible
smooth representation of the local points occurring in each Hilbert summand. The split
chart pulls the representation and its occurrence back to the matrix group. The theorem
`unitaryOccurrenceCoefficients` shows that the nonzero spherical fixed space in the Hilbert
summand gives a nonzero fixed space in the smooth model. The occurrence is injective by
irreducibility. Its composition with the inclusion of the summand into the ambient space
lifts to the smooth part of the ambient action. Compatibility with the Hecke corner then
transfers the prescribed scalar on the fixed vectors to the local model.

For both smooth models the corner elements killing a chosen nonzero fixed vector are exactly
the kernel of the common character. `Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff`
identifies the models, and `biSmoothMatrixCoefficients_equiv` equates their coefficient
spaces. To apply this result to a member coefficient, the proof shrinks each of the two
open stabilizers to a compact open subgroup and transports it along the split chart.
`unitaryOccurrenceCoefficients` then places the resulting coefficient in the common span.

## The functional equation and evaluation

The chart from the local points to units of the completed algebra allows the common model to
be read on those units. The member coefficient vanishes at nonunits by `placeCoefficient`.
The split-algebra theorem `splitSimpleAlgebraGammaExists` therefore supplies a nonzero
functional-equation multiplier for both coefficient families, with one additive Haar measure.
The transport `divisionMemberZetaHaarChange` moves the two given zeta pairs to this measure.
The measure ratio is a common positive number `b`. Its uniqueness follows by evaluating
the measures on a compact neighborhood of zero of finite positive measure. The direct and
dual rational functions gain the factors `b` and `b²`, respectively.

The proof excludes the finite sets of real parameters where the denominator polynomials,
the direct numerator, or the gamma numerator vanish at the relevant spectral points. At
such regular parameters the functional equation says that `b` times the original quotient
is the value of the common multiplier. The nonzero multiplier and direct value give nonzero
reflected dual values on that ray and thus a nonzero dual rational function. Cancelling `b`
proves equality of the original quotients.

The local functional equation is Godement–Jacquet, *Zeta Functions of Simple Algebras*
(1972), Theorem 3.3, printed pp. 30–31. The identification via the spherical Hecke character
is the spherical determination used in Cartier, *Representations of p-adic groups* (1979),
§§4.2–4.4. The occurrence and compact-open admissibility are the local inputs to the
factorization of automorphic representations. See Getz–Hahn, *An Introduction to Automorphic
Representations* (2024), Theorems 5.3.9, 5.7.1 and 6.6.1–6.6.2.
