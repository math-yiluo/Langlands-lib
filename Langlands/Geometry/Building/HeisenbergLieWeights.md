# The root weights of Heisenberg chart tangents

For a smooth affine ambient group over a field \(k\), fix a represented root
group and its represented doubled root group, with the supplied
`DoubleRootCommutatorPairing`. For a split torus, a nonzero character \(a\),
and no roots \(na\) with \(n\ge 3\), `quotientRootPointLie` sends a rational
point of the first root subgroup to the Lie vector of its image in the
quotient. The representing root group and the vector quotient are affine.
The definition composes the inverse representing point equivalence, the
quotient homomorphism, and the intrinsic `rootQuotientPointLieEquiv` with
inclusion into the ambient Lie algebra.

Fix a Heisenberg normal form with weight coordinates on the quotient and the
doubled root group, and a bilinear cocycle in those coordinates.
`ratCenter_act` reads the existing chart action on rational points. It gives
scaling of the central coordinate by the square of the root character value.
For a tangent with chart coordinates \((\epsilon v,0)\), this action on any
affine scalar test multiplies the first coordinate by the root character
value at the constant torus point and preserves the zero second coordinate.
Multiplication on the first coordinate is the same as scaling \(\epsilon\).
Naturality of the chart coordinates and the representing inclusion then
show that the differential gives a vector of weight \(a\) in
`map_lieOf_vector_mem_weightSpace`.

`map_lieOf_ratVec_zero_eq_quotientRootPointLie` takes \(v\) to be the vector
coordinate of a rational point. The quotient map reads that coordinate,
so the differential along the quotient has the same Lie coordinates as the
vector-group point-to-Lie map. The weight condition identifies its image
in the ambient Lie algebra with the intrinsic quotient point-to-Lie vector.
The independence of weight coordinates for the vector-group comparison
allows the chart coordinates and the coordinates used to define the
intrinsic map to differ.
