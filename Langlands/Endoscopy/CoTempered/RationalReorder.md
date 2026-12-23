# The two reordering integrals from rational points

`BlockOrders.DiagonalChange.matched` constructs the two reordering
integrals used in the comparison in AGIKMS, Theorem 6.5.1, Steps 1 and 2.
The source parabolic of the lift and the pullback of its target to the
same Levi determine the pair for standard integration. The construction
works at a single twisted parameter in either flag change covered by
`DiagonalChange`.

On the connected reductive group, `DiagonalChange.onPoints` uses the
geometric radicals in the root presentations. The compact subgroup
containment theorem for their point images gives both compact exhaustion
conditions of `ReorderDomain`. The diagonal, block and uniformizer data,
the special compact subgroup with its Iwasawa and Levi trace data, and the
tempered coefficient bounds for the admissible finite length module give
the other two conditions by `DiagonalChange.converges`.

For `matched`, identify the rational point group with an open normal
subgroup of finite index in the induction group, containing both radicals.
The source parabolic, Levi and two radical identifications are supplied,
as is an equivalence between the twist on rational Levi points and the
pullback of the restricted inducing module. `ReorderDomain.extend`
transfers the integral domain and modulus conditions. `Measures.map`
transports the given Haar measures and their compatible quotient measure.
`ReorderDomain.matched` uses the resulting data, closedness of the Levi,
the specified extension on the inducing space and a common nonzero scalar.
The two resulting operators use the same lift and measure. This calculation
does not choose the lift, prove the scalar to be the prescribed normalization
or identify the resulting maps with previously specified arrows in the
standard module diagram.
