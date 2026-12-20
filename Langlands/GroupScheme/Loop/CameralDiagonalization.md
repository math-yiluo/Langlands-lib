# Geometric conjugacy for cameral transport

This module supplies the regular semisimple conjugacy calculation for
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.5.4
(p. 45). It uses the cameral description of Propositions 2.4.2 and 2.4.7
and Lemma 2.4.4 (pp. 33–37) in its normalized form.

A `Diagonalization` consists of coordinates on a given frame and an element
of the split group taking the regular toral tangent to the split Kostant
section. The coordinates come from full faithfulness of the affine spectrum
functor. The regular open in the twisted chart pulls back to the split
regular open. The root datum isomorphism preserves this open, so the
coordinates evaluate the discriminant to a unit. Over an algebraically
closed field in good characteristic, the toral tangent and the section
have the same invariant, giving a conjugating group element by
`LieRegularSemisimpleStatement.conjugate`. This proves `diagonalization_exists`.

For `conjugateAt_geometric` both parameters must be regular on the test.
The frame map must preserve the outer frame of the specified lift on this
test. Diagonalize the lift and its image. The projection from the first-order
thickening is represented by an algebra map in affine coordinates. The
Cartan coordinates and diagonalizing elements pull back along it by
naturality of the adjoint representation. Applying `conjugate_of_values`
on the thickening thus gives the pullback of a conjugating element already
defined on the original test. `conjugateAt_of_evaluation` applies this to
the two tangent points of the Kostant centralizer using root evaluation
and its normalization. The argument assumes a descended Kostant pair and
the specified evaluation on its centralizer.
