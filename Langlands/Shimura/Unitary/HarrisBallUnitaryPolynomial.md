# The norm-one action on the weighted polynomial closure

The ball action for the Harris norm-one matrix group uses its distinguished
factor of signature \((r,1)\). `ballUnitaryCompactMatrix` restricts this
projection to the compact subgroup. Its image is `ballStabilizerSet r`, the
form-preserving matrices fixing the ball origin. One inclusion follows from
`harrisUnitaryCompact_eq_ballStabilizer`. For the other, `ballUnitaryLift`
places a form-preserving matrix at the distinguished place and the identity
at every other place. The signature-adjoint formula supplies an inverse for
the distinguished matrix. When it fixes the origin, the lift belongs to the
compact subgroup.

For a complex normed coefficient space, a regular `BallLeviAction` and a
`BallSectionWeight` given by its
trivialization operators, `ballUnitaryPolynomialAction` specializes
`ballPolynomialAction` along the distinguished-factor projection.
On the ambient \(L^2\) space it agrees with `ballUnitaryAction`, so each
operator preserves the norm. Joint continuity for a finite set of places
follows from `continuous_ballPolynomialAction` and continuity of the
matrix projection.
