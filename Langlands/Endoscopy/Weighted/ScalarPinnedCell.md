# Comparing pinned representatives by simple root vectors

## Identifying the lowering element

Let $e_a$ be the pinning vector for a simple root and $y_a$ the tangent
of the negative root map linked to the positive map of scale $c_a$.
The bracket identity of `RationalPinned.negative_bracket` and the action
of the coroot on the simple root line give

$$
 [[e_a,y_a],e_a]=c_a(e_a+e_a).
$$

`PinnedOrbit.linked_of_double` characterizes $y_a$ by this equation on
the negative simple root space when the scales and Weyl group order
are units. For this root the reflection forces two to be invertible, so
the right side is nonzero. Any solution thus spans the one-dimensional
negative root space. The multiple giving $y_a$ must have scalar one by
the double bracket equation. This description only uses addition, the
bracket and integer multiplication in the displayed identity.

## Comparing the two orbits

A `PinnedOrbit.CellMap` has an additive bracket-preserving map between
the split Lie algebras, an identification of simple roots preserving the
pinning vectors and negative simple root spaces, and compatibility with
the adjoint actions of positive unipotent points. The fields may differ.
For matching scales, apply the double bracket characterization in the
target and sum over the simple roots to identify the lowering elements.
Mapping a positive unipotent translate of a shifted Cartan vector now
gives a translate of the corresponding shift in the target. This is
`CellMap.cell`.

`LeviExtension.pinned_conjugate` uses this criterion with the two
coefficient charts of local Lie families. It assumes that the map also
carries the chosen Cartan vectors and the lower rational representative
to the specified Cartan vector and scalar extension, respectively, in
these charts. The latter extension and the upper representative then
belong to the same upper pinned cell. `KostantChart.rational_move`
conjugates them by a rational point of the upper Levi. This criterion
keeps the construction of the comparison map separate from the proof
of rational conjugacy.
