# Rational adjoint action and the model unit

[Halleck–Dubé, §16.1, pp. 149–150](https://arxiv.org/pdf/2611.26750v1#page=149)
uses the Lie algebra of the ambient group over a local field $F$, the unit test
of the integral Lie lattice and the quotient of Haar measures on rational
points. The regular centralizer in the definition is a group scheme. For
integration the subgroup needed is the stabilizer of the Lie element in
$G(F)$. This module gives the ambient data and states the identification of
these two descriptions of that subgroup.

Let $G$ be an affine group scheme over $F$. `RationalLie.Space G` is the
additive form of the kernel of reduction from dual numbers to $F$, with the
[Lie bracket on the tangent kernel](../../GroupScheme/Lie/FieldAlgebraLie.md).
The scoped action `rationalAdjoint` applies the adjoint representation to the
coefficient point of a rational section. The action laws follow from the two
multiplicative maps. For a locally finite type group `conjugation` gives an
$F$-linear Lie automorphism, using bracket preservation by the adjoint action.

Take an integral model $M$ over the valuation ring. `lattice M` uses the
[image of its integral Lie module](../../GroupScheme/IntegralModel/LieLattice.md)
in this tangent kernel. `smul_mem_lattice` applies the model's
[adjoint invariance](../../GroupScheme/IntegralModel/LieLatticeAdjoint.md)
to both an integral point and its inverse. The compact open subgroup of
integral points determines `groupHaar M`. The theorem `groupHaar_self` gives
its mass one by the defining property of normalized Haar measure.

`StabilizerStatement` asks for closedness of each rational Lie stabilizer
and for a continuous group isomorphism with continuous inverse from $J(F)$
onto this stabilizer whenever an affine closed $J\to G$ represents the
[Lie centralizer](../../GroupScheme/Lie/ElementCentralizer.md). It requires
the map into $G(F)$ to be the one induced by the given morphism.

For smooth $G$ the constructor `ofModel` supplies the ambient action, the unit
set, the normalized Haar measure and Borel quotient spaces for
[LieSumData](StableMeasure.md). It uses finiteness of the Lie module for a
smooth affine group. Its other arguments are the points, closedness of their
stabilizers, the real Haar measure and the family of vertices on each quotient.
The constructor does not require a reductive special fibre. For the unramified
application one takes a reductive model and specifies the centralizer measures
separately, allowing the compatible normalization in
[Remark 17.7, p. 173](https://arxiv.org/pdf/2611.26750v1#page=173).
