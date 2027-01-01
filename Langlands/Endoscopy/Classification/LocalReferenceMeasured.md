# One set of measured ordered rows for the two chart arguments

This internal comparison for AGIKMS §1.6 (pp. 21–22) and §5.4
(pp. 102–103) starts with `Atlas.MeasuredRows` on the ordered cuts
in row normalization. It constructs the reference chart using the
same measured classes.

`Datum.raw_adjust` shows that adjustment by a unit multiplies the
raw factor by that unit. The extension by zero commutes with scalar
multiplication, and the twist root and discriminant ratio are unchanged.
For the ordered entry this unit is `orderedUnit`, whose inverse in
the coefficient field is `tensorRatio`.

`originalOrbits` therefore multiplies the source coefficients by
`tensorRatio`. `originalClasses` keeps the row map, scales and both
bijections with rational class lists. In `originalSource` the old
quotient equivalence, measure comparison and orbit identification
still apply. The two reciprocal factors cancel in each source weight.
`originalTarget` retains the diagonal product comparison unchanged.

Coverage gives a chart with the required component. Its ordered
entry equals the measured entry by uniqueness of lookup in the
same atlas. `installed` uses this identification to retain the
principal entry and the component test. `reference` adds the
discriminant normalization of the recorded scales, the unadjusted
transfer coordinate and the two principal entries at the ordered
factor keys.

With a trivial endpoint and the point motions for these data,
`charts_and_products` gives both the mixed grid evaluations from
the measured rows and the reference product tests for the same
row table. The proof uses `Motions.atRow` to return to row
normalization. No second list of measured ordered orbits is required.
