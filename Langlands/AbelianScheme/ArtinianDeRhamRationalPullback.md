# Corrected pullback of rational abelian homomorphisms

`deRhamRationalPullback` extends the corrected degree-one pullback for
abelian homomorphisms of actual square-zero reductions to their rational Hom
groups. It uses the supplied finite affine covers of the thicker schemes
over the Artinian local rational base. Its values are linear over the thicker
base ring, with the rational scalar structure obtained by restriction along
its rational algebra map.

Additivity and vanishing on zero give an integral linear map on each Hom
group. The tensor universal property extends it rationally, sending a pure
tensor `q ⊗ f` to the corrected pullback of `f` multiplied by `q`. The
extension agrees with the integral pullback on the canonical image and
sends the identity to the identity. Induction in each tensor variable reduces
compatibility with composition to the integral composition rule and scalar
multiplication of the resulting linear maps. `deRhamRationalEnd` is the
unital rational algebra map from the opposite rational endomorphism algebra
to the linear endomorphisms of the degree-one de Rham module.
