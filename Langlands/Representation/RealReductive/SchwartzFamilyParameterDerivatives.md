# Parameter derivatives of invariant group derivatives

`IsJointlySmoothZeroGroupFamily` is smoothness in the group exponential
coordinates and the real parameter together.
`parameterDerivative_mixedInvariantDerivative` differentiates a mixed
invariant word applied to a parameter derivative slice. Evaluated at a
parameter direction, the derivative is the same invariant word applied
to the next parameter slice in the ordered tuple of directions.

The proof reads joint smoothness in the exponential manifold charts of
the identity component. Pullback along a left or right exponential
curve converts a group derivative into a derivative in one real
variable. Symmetry of the second Fréchet derivative commutes it with a
parameter derivative. Induction over the group word and the
higher-derivative formula for the parameter slice give the result.
