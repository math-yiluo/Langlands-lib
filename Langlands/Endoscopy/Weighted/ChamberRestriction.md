# Restricting heights to a smaller space of directions

Halleck-Dubé, Definition 16.9 and Remark 16.10, p. 153, uses global
weights at a set of places. The passage from local to global directions
can involve both a projection and a degree factor. `ChamberRestriction`
isolates the linear geometry of this operation. It specifies a map
from the smaller space of directions to the larger one, its adjoint on
heights, and a choice of a larger chamber for each smaller chamber.
Every direction in the closure of the smaller chamber must map into
the closure of the chosen chamber.

`SupportsChambers` says that each chamber vertex maximizes the pairing
with every direction in the closed chamber. For positive orthogonal
sets this follows from the gallery inequality in `WeightProjection`.
Conversely, at a point on the common wall of two adjacent chambers
the two vertices have equal pairing. A small perturbation along any
direction perpendicular to the wall normal still belongs to both closed
chambers, since the roots zero at the wall remain zero and the other
signs persist. Taking differences shows that the vertex jump is a
multiple of the normal. A regular direction in the first chamber shows
that the coefficient is nonnegative.

`ChamberRestriction.maximizes` transfers the maximizing property by
adjointness, even when testing against vertices of larger chambers
outside the chosen image. `ChamberRestriction.positive` then gives
positivity of the projected heights for any nonnegative scale.
