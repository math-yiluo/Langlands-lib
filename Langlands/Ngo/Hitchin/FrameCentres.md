# Distinctness and coverage of translated frame centres

`FramedFibre.frame_centres` applies to a splitting cover of a curve over an
algebraically closed field. The map to the field is `curveMap`, and
`underlying` forgets the frame and projects back to the original curve.
Given finitely many closed points on the splitting cover, take the finite
set of their underlying rational points. On any finite enlargement one
can use any choice of one frame per point. Translating by all inverse deck
elements gives distinct closed centres containing the given points.

Indeed, representability identifies frames with torsor sections. Over a
field every locally constant group element is constant, so the torsor
condition gives a unique translation between frames of the same point.
The inverse in the translation cancels the inverse in the prescribed
right action. The two projections of the pullback give the corresponding
uniqueness on the splitting cover. Finally `pointEquivClosedPoint`
identifies sections over the algebraically closed field with closed points,
using local finite type of the splitting cover over that field.
