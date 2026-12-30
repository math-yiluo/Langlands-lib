# The volume bound away from the nilpotent cone

`CartanSaturation.nonNilpotent` proves `NonNilpotentStatement`. Let $z$ have nonnilpotent adjoint
in a Killing algebra $L$. Its adjoint Jordan decomposition gives an element $s$ with nonzero
semisimple adjoint such that $z$ belongs to the proper subalgebra $H=\ker(\operatorname{ad}s)$.
The decomposition and `isUnit_adjointCentralizerTransverseAction_jordan` apply because the
radical of $L$ is zero, so the centre quotient is Killing. `hasCentralRadical_adjointCentralizer`
shows that the smaller algebra $H$ satisfies the radical hypothesis of the induction step.

By `CartanSaturationTransverse`, the complement $P=[s,L]$ lies in $[z,L]$ and there is a
neighbourhood of $z$ in $H$ on which the centralizers lie in $H$ and the two half-discriminant
factors differ by a fixed positive multiplier. Choose additive Haar measure on $H$ and apply
`ChartStatement` with this decomposition, taking its compact open transverse box $V$ small enough
that $U=z+V$ stays in that neighbourhood. Apply the chart comparison to the full box to obtain
an ambient neighbourhood $K$ of $z$.

The assumed lower-dimensional estimate on the compact set $U$ gives the input to
`Descent.slice_bound` in `CartanSaturationTransport`. Its finite collection of representatives
comes from `CartanSaturationFinite`. Translation invariance identifies the resulting volume
in $U$ with the transverse volume in the chart formula. Multiplication by the fixed positive
chart constant gives the required uniform bound on $K$.
