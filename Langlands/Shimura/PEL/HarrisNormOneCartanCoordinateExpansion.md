# Exponential-polynomial expansions of norm-one Cartan character profiles

On a Cartan slice through a regular norm-one point, the complex profile
is the product of the placewise eigenvalue Vandermonde determinants
and the regular character. Its absolute value is
\(\sqrt{|\Delta|}\,|\Theta|\) in the normalization of
`harrisAbsoluteWeylDiscriminant`. The determinant of a norm-one
similitude has absolute value one at every place, by applying the
determinant to the defining similitude identity. The diagonal Weyl
discriminant formula then identifies its square root with the product
of the unordered eigenvalue gaps.

Fix a Haar measure `μ` on the full norm-one group, a representation `P`
tempered for `μ` with central character `χ⁻¹`, and a regular trace character
`Θ` satisfying `P.IsRegularCharacterFunction μ χ Θ`. Compose the weighted
profile with the affine map \(x \mapsto y + Lx\), and take an open,
preconnected domain on which every resulting group point is regular
semisimple.

The theorem `harrisNormOneCartanLineEquations` gives a monic
constant-coefficient ordinary differential equation in each coordinate
direction. Applying `coordinateODEExpansion` gives an expansion in
products of monomial exponentials whose modes come from the ordered
roots of these equations. The mode families are fixed across domains,
and the coefficients may depend on the domain.

The classical Cartan expansion in compact characters and split
exponential polynomials is displayed in Harish-Chandra's *Discrete
Series for Semisimple Lie Groups II*, §19, p. 43, before Lemma 34.
