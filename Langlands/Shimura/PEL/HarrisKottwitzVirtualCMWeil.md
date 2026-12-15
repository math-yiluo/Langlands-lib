# The diagonal Weil frame from a CM lift

Fix a virtual reference, a splitting of its diagonal projector and a translate
by $a$. The map `transferRow` takes a rational row on the source of a diagonal
isogeny to a `DiagonalWeilFrame`. The input row is for the reference polarization
pulled back along the composite of the isogeny, inclusion of the summand and
action of $a$. Rational Tate functoriality identifies this composite on vectors
and gives equivariance of the transferred basis. The rational Weil pullback
identity proves the pairing formula with the given twist coordinate.

For an elliptic rational element and a CM lift with its equivariant isogeny,
`exists_cmWeilFrame` constructs such a frame. It first uses
`exists_geometricPeriod` to specialize the normalized complex period form.
Then `exists_translated_cmFactor` compares the translated pullback with the
CM average precomposed by a field element $c$. The row is
$x\mapsto\Psi(1,cx)$ for the trace-basis average $\Psi$ of that period form,
by `RegularCoordinates.scaled_average`. Uniqueness of a rational algebra
structure identifies the coordinates for the abstract number field with those
for the rational subalgebra. The conclusion retains both the polarization
equality and the formula for the row, with the same $c$.
