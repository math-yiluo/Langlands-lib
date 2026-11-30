# The σ-lift character identity

`Langlands.BaseChange.sigmaLiftCharacterIdentity` proves
`SigmaLiftCharacterIdentityStatement.{u, v, uV, uW}`. Let `F` be a nonarchimedean local field
of characteristic zero, `E` a cyclic `F`-algebra with generator `σ` and its module topology,
and `π` and `τ` irreducible admissible representations of `GL_n(F)` and `GL_n(E)`.
For an isomorphism `A` of `τ` onto `τ^σ` and a constant `c : ℂ`, the σ-lift condition on
concordant test functions is equivalent to the Shintani identity
`Θ^A_τ(δ) = c Θ_π(γ)` at associated regular points. Both conditions require `c ≠ 0`.

## Proof

`concordantIntegralComparisonReduction` gives equality of the integrals of integrable
concordant functions. It uses the local Haar pushforward formulas
`ordinaryWeylHaarLocalPushforwards` and `twistedWeylHaarLocalPushforwards` and the open,
conull regular loci given by `regularSemisimpleOpenConull` and `sigmaRegularOpenConull`.
The norm identifies the torus measures on the common domain, and the ordinary orbital
integrals vanish off the norm image by concordance.

`sigmaLiftCharacterIdentityReduction` combines this integral comparison with two
applications of `twistedCharacterLocalIntegrability`. The instance `.{u, u, uV}` is
used in degree one with the identity intertwiner to obtain ordinary characters of
`GL_n(F)`. The instance `.{u, v, uW}` gives twisted characters of `GL_n(E)` for the
given intertwiner `A`, including when `E` is a product of fields.
In the forward direction the reduction uses the local character values and regular
transfer to compare localized concordant test functions. In the reverse direction it
uses local integrability to compare the integrals of concordant test functions weighted
by the characters.

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle*, Mém. SMF 124 (2011), II.2.8–II.2.11, printed pp. 67–73.
Section II.2.8 compares the product-algebra and field cases using convolution of
test functions and multiplication of the group elements in the factors.
The proposition in II.2.9 follows from the character theory and the ordinary and twisted
Weyl integration formulas in II.2.10, formulas (1) and (2).

Clozel, *Characters of non-connected, reductive p-adic groups*, Canad. J. Math. 39
(1987), Theorem 1, printed p. 153, gives the characteristic-zero character theorem
for non-connected reductive groups.
Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
Formula* (1989), Chapter 1, Proposition 2.2, printed pp. 11–12, applies it to the
twisted character attached to the canonically normalized intertwiner over a cyclic
field extension.
