# Numerical rows in a placed diagram

The correction terms for the signed words in the reduction of
Mœglin–Waldspurger I.6.3(13) must use the same numerical rows as the
product over root fields. This module identifies their coefficients.
It assumes the twist preserves the base, the symmetry lifts to permutations
of the absolute roots, and the torus complexes have a placement for the
chart powers.

`DiagramRootSymmetry.representative` chooses the positive direction of
a chart orbit. The reflection of each absolute root in itself gives a
bijection of opposite fibres and transports witnesses to the occurrence
of a double. Hence the positive representative retains the orbit length
and multipliability. For a selected place, `Placement.idx_back` uses
density to reach its embedding from the identity embedding by the inverse
Weil action. Selection absorbs the possible change to the opposite copy.
`idx_fibre` uses the lifted symmetry on this translate, and `rows_multiple`
reads off the multiplicity flag on every row.

`Placement.reads` assumes the geometric norm values, the dual cycle law,
and an expression for the dual point up to a differential. The embedding
of the root field detects the value $-1$, even after inversion. The dual
coordinate, with either copy and either chart power, detects both $1$ and
$-1$. These tests give exactly the scale and the adjustment in
`PinnedArgument.Row.Reads`. In particular, the scale is halved at a
negative geometric sign only for an even length. Finally `rows_back`
applies the signed invariance theorem when both points are fixed modulo
the differentials and the scalar action fixes $-1$.
