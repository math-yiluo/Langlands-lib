# Local values and completions at the frames of a disc

`FramedFibre.IsValue` is a relation between geometric points of the
curve and natural numbers. A witness is a power series disc through the
point and a Weyl-equivariant toral model of the restricted cover. The
model must have nonzero discriminant and finite cameral algebra, and its
Lie defect dimension gives the number. Every lift of the disc to the
splitting cover must satisfy `Completes`, which identifies the completed
local ring at its centre with the power series ring via that lift.

`value_of_disc` verifies this last condition for all formal discs in the
local comparison, including after extending the field. The structure
morphism of the splitting cover is smooth of relative dimension one by
étaleness and smooth base change. The projection of a lifted disc to the
original curve over the smaller field is the original disc composed with
extension of power series coefficients. The Cartesian projections verify
this identity, and taking constant coefficients verifies the centre. Now
`FormalDisc.completion_of_projected_disc` applies using the closed immersion
of the order-two truncation of the original disc.
