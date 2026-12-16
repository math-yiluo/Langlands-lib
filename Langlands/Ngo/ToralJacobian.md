# The coordinate Jacobian and the root discriminant

The source for the quotient, dilation and discriminant is Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §1.1, pp. 8–9 and §1.10, p. 20, through Lemma 1.10.1. The published
text has literature ID `ngo-2010-fundamental-lemma-published` and SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The following statements are supporting coordinate formulas. This module
does not prove them.

## Changes of homogeneous generators

`ToralGeneratorChangeStatement` fixes two systems \(F,G\) as in
`Langlands.Ngo.ToralGenerators`. For the change \(H=F^{-1}\circ G\), the
polynomial \(H(T_i)\) has weighted degree \(d_i^G\) when \(T_j\) has weight
\(d_j^F\). Its Jacobian determinant is a constant in \(k^\times\). This is
motivated by decomposing each change polynomial into weighted homogeneous
parts and using injectivity after substitution, then differentiating the
inverse substitutions. The formulas apply with any two such presentations,
without any hypothesis on the characteristic for this comparison. They allow
substitution in truncated power series rings with the same weights, and the
Jacobian factor of a change of generators stays a unit.

## The quotient

`ToralJacobianStatement` uses a finite reduced based root datum on full finite
free lattices over a field satisfying `GoodCharacteristic k b`. For every
system \(F\) of homogeneous polynomial generators and every lattice basis \(B\)
indexed by `Fin (Module.finrank ℤ X)`, it states that some \(c\in k^\times\)
satisfies
\[
  \det(\partial_j F_i)^2 = c\prod_{\alpha\in\Phi}d\alpha
\]
in the polynomial ring in the coordinates of \(B\). Here \(F_i\) denotes
`F.polynomial B i`. The product is the image of `rootDiscriminant k P` and
includes **both** signs of each root. This explains the square and allows the
sign from choosing one root per pair to be absorbed in the unspecified scalar.
For a torus the product is one, and the convention also covers rank zero.

The formula refines the étaleness away from the discriminant in Lemma 1.10.1.
It is motivated by the codimension-one calculation on the covering space.
At the generic point of a single reflection hyperplane the normal coordinate
is squared and the tangent coordinates are unchanged, giving multiplicity one
for the Jacobian. Away from these hyperplanes one expects an invertible
Jacobian. Unique factorization then leaves only the scalar factor. Both the
identity and the change-of-generators assertion concern formal polynomials,
including when the ground field is finite.
