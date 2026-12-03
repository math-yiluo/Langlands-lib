# Additive integration in unit coordinates

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaUnitCoordinates`
proves that the units are conull for additive Haar on a finite-dimensional algebra
over a nonarchimedean local field, with the module topology and Borel σ-algebra.
It also describes the forward additive Haar modulus and controls the part of
compact scalar support where that modulus is at most one.

## Conullity and density

In a basis, the regular determinant is the determinant of a matrix of linear
coordinate polynomials. This polynomial is nonzero because its value at the
coordinates of `1` is one. Nonvanishing of the determinant is equivalent to being
a unit. The nonzero polynomial is nonvanishing almost everywhere for the
product Haar measure, and additive Haar uniqueness gives the same conclusion for
any normalization on the algebra.

For a finite extension `F` of `ℚ_p` with its local-field topology and
normalized absolute value, `simpleNormModulus` is the normalized absolute
value of the regular determinant. On a central simple algebra of degree `n`
it is the reduced norm weight at exponent `n`. The density used in
`simpleUnitHaar` is its inverse. The measure comparisons use the module
topology on the algebra and the Borel σ-algebras of the algebra and its unit
group. Multiplying the restriction of a function to the units by the forward
modulus cancels the density. The conullity of the unit locus then gives the
same integrability criterion and integral as on the additive algebra.

## Bounded modulus

Let the algebra be finite-dimensional and simple over the p-adic field `F`
above, with its module topology. Every compact set of units has a positive
lower bound for its modulus. The modulus of a scalar is its normalized
absolute value raised to the algebra's dimension. Thus the scalar multiples
of that compact set with modulus at most one have bounded scalars. A compact
dilate of the integer ring contains those scalars. Multiplication maps the
product of that dilate and the compact set into a compact subset of the
algebra. A compact open additive subgroup contains this subset, and its
characteristic function supplies the cutoff `exists_test_eq_one_of_boundedModulus`.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, printed p. 51, pass between additive and
multiplicative measures using the reduced norm modulus. In the proof of
Proposition 5.6, printed pp. 66–67, they use compact support modulo scalars
to control convergence of an exchanged integral. The bounded-modulus cutoff
expresses part of this control through the compactness of the field's integer
ring and continuity of multiplication.
