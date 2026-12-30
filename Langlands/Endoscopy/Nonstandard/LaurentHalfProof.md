# One side of the Laurent comparison

`laurentHalf` proves `LaurentHalfStatement` by applying
`laurentHalfReduction` to two geometric results.

* `laurentPinned` constructs the full Levi family, the characteristic
  extending over the disc with regular generic fibre and the pinned
  description of the orbit.
* `laurentCameral` identifies the chart torus with the cameral torus
  compatibly with the character coordinates.

The reduction transports the stabilizer measure by that isomorphism
and compares the stable value with the discriminant factor times the
stable Lie orbital integral. It retains the quantifier over measure
systems and the compatibility hypothesis `Uses`. This is the comparison
for one datum over the Laurent field.
