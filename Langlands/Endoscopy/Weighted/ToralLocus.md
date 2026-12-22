# Transporting equality of integral loci

`LocalLevi.IntegralPair` records simultaneous diagonalization of two rational
Levi vectors at regular toral points together with equality of their integral
loci. The latter says that for every rational ambient group element, the
two translated vectors in the ambient Lie algebra either both lie in the
model lattice or both lie outside it.

`IntegralPair.of_stage` transports these properties to a specified model
over an unramified extension. The first vector comes from the ground field,
and the second is given in the lower group's tangent space with extension
coefficients. The torus alignment transports their common geometric
diagonalizer, as in `ToralTransport`. The differential of the extended Levi
inclusion carries the second vector to the same ambient vector as first
applying the original inclusion over the extension and then transporting it.
This is `LeviExtension.stage_inclusion`, by naturality of the tangent kernel
under base change and commutativity of the square of group morphisms.

Pull an arbitrary upper rational element back by the ambient isomorphism.
The adjoint action commutes with the differential, and both directions of
the integral model isomorphism preserve the Lie lattice. The two upper
lattice tests therefore reduce to those in `SameIntegralLocus`.

Simultaneous rational Levi translation preserves `IntegralPair` by right
multiplication of the testing element by the image of the translator.
`ClassMatch.integralMatch` uses this fact and uniqueness of the partner
under joint diagonalization to pass from a pair to the integral comparison
for matching classes, allowing arbitrary choices of representatives.
