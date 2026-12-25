# Proof of movement on the packet table

`initialMovement` proves `InitialMovementStatement`. A nonzero induction
column has a positive entry. Pair restriction realizes that entry by a
tempered occurrence, so the isolated splitting in `InitialSupported` applies.
It writes the entire column as two basis elements. They differ because every
coefficient is at most one. The support condition puts both in the same group.
Linearity of `InitialColumn.classes` now identifies the class of the column
with the sum of the two classes for any choice of the class function.

On a connected group, take classes after pullback. The maximal cuspidal
presentation lets `initialRationalExchange` identify the dual of the first
label with the second. On a full even orthogonal group start with the
specified label of positive multiplicity. In the signed case, reorder the
two basis elements to put this label first. Applying the same sum computation
with packet model classes gives the required degree-one equality in
`InitialComponent.OneStep`. The first part of `initialComponentExchange`
then gives the other label. In the plane case its second part gives a
nonfixed label directly.

In each case `JacquetHead.Action` identifies the inverse permutation with
that group's assigned duality. Equality of table codes at the same group
would force equality of the underlying labels. Thus the chosen entry moves.
