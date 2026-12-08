# Weyl symmetry and evaluation of the normalized position polynomial

`unitaryPositionPolynomial_properties` proves `UnitaryPositionPolynomialStatement c`
from its two parts: the twisted Weyl relation for the coefficients and the character
evaluation of the polynomial.

For a Weyl element \(s\), the proof defines a \(\mathbb{C}\)-algebra endomorphism of
the group algebra of the local cocharacters. It sends \([\lambda]\) to
`chartWeylFactor s λ` \(\cdot[s\lambda]\), where `chartWeylFactor s λ` is
\((\sqrt p)^{\operatorname{weylExponent}(s,\lambda)}\). The exponent and the
cocharacter action are additive, so this rule extends multiplicatively. Since the
action of \(s\) is injective, the coefficient of the image at \(s\lambda\) is the
factor times the original coefficient at \(\lambda\). An element fixed by the map
therefore satisfies the twisted coefficient relation `HasTwistedCoefficients`.

After the coefficients of the polynomial at \(w\) are included in this group algebra,
the map permutes its linear factors by \(s_w\). The exponent formula
`weylExponent_positionCocharacter` accounts for the change in each factor's
normalizing scalar `unitaryPositionFactor`. The included polynomial is therefore
fixed, and so are its coefficients. Character evaluation sends each normalized
position monomial to `unitaryPositionValue`, which gives the evaluation as the product
of the linear factors \(X-\) `unitaryPositionValue c (complexSqrtPrime p) ξ w k`.

The module also proves `unitaryBaseChangeEigenvalues_eq_of_coeff_eq`. Suppose that two
characters `ξ₁` and `ξ₂` of the unitary torus have equal evaluations on every
coefficient of the position polynomial at \(w\). Then their evaluated polynomials
agree, and so do the root multisets of these products of linear factors. Injectivity
of the inclusion of units into the complex numbers then gives
`unitaryBaseChangeEigenvalues c ξ₁ w = unitaryBaseChangeEigenvalues c ξ₂ w`.
