# Ordinary selected tests and the global convolution

Fix a finite set $V$ with tame complement, local Haar measures at $V$,
finite adelic Haar measure $\nu$, infinite Haar measure $\beta$, and Haar
measures $\alpha,\delta_0$ on the positive split parameter and the norm-one
group. The selected ordinary test uses a Schwartz–Bruhat function at
each place in $V$ and a smooth compact smoothing factor $\varphi$ at
infinity. The local field identifications must be bicontinuous and agree on
the ground field.

`kpJointLinearNormalization` is the ratio of `kpJointLinearMass` to
`kpJointLinearScale`. The numerator compares the selected finite measures
and the probability on the outside levels with $\nu$. The denominator
converts from the product measure to the split operator convention.
The ratio is nonzero by positivity of the first factor and nonvanishing of
the second. It is independent of the test functions.

`kpAmbientTest.selected` identifies the ordinary ambient test on every
input with this ratio times `kpJointLinearOperator`. The finite test is
`kpJointFiniteLinear`, and the infinite source is `kpJointArchTest` in
joint coordinates. Continuity and compact support of the finite tensor
and the full adelic test are hypotheses. The proof first uses
`kpAmbientTest.finite_apply` to obtain `kpAmbientTest.selected_finite`.
Next `kpJointArchSquare.integrated` and `kpJointLinearArch.kernel`
identify the infinite action after cancelling the coordinate maps.
Finally `kpJointLinearOperator.product` expresses the global operator
as the same two integrations with its split measure factor. Cancelling
this factor gives the formula.
