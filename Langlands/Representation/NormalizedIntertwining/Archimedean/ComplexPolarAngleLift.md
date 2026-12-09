# A smooth angle parametrization of the complex compact polar lift

The unitary matrix `polarAngleCompact` has bottom row
\((\sin\alpha,\cos\alpha\,e^{i\theta})\), indexed by \((\alpha,\theta)\).
The identity \(\sin^2\alpha+\cos^2\alpha=1\) gives the unit row used in its
construction. Its entries are smooth functions of both angles, so the
matrix is smooth in the unit-group charts. At a complex place,
`complexPlaceSignedPolarAngleCompact` inserts the two-by-two block and
multiplies by the prescribed diagonal sign.

Substituting \(\alpha=\arcsin t\) gives `complexPlaceSignedPolarCompact`
for every real radial coordinate \(t\). If the adelic group projection
is a covering map, `exists_complexPlacePolarAngleLift` lifts the angle
chart through the given polar lift's value at \((0,0)\). Pulling back the
angle lift along \((t,\theta)\mapsto(\arcsin t,\theta)\) gives the original
polar lift by uniqueness on the connected parameter plane. This
expresses continuity at \(t=1\) through a continuous change of variables
from the smooth angle chart.
