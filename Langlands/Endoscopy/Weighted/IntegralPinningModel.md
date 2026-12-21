# Testing integral torus points in an ambient model

In the unramified normalization of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.6.3, p. 164, the geometric
cochain must take values in the integral torus over the maximal
unramified extension. The factors defining it are calculated in the
ambient group.

`IntegralPinningModel` takes an `IntegralPointModel` and a closed
inclusion into a group model. The inclusion on geometric points is
required to agree with the torus embedding in the chosen coordinates.
`units` transports the ambient `unramifiedUnit` subgroup through those
coordinates. Galois stability and inertia invariance follow from the
description of unramified units by integral coordinates defined over
the inertia fixed field. For local constancy use a finite field of
definition and its open fixing subgroup.

`mem_iff` identifies the inverse image of `units` under the torus
embedding with the range of `IntegralPointModel.inclusion`. The
closed immersion gives `unramifiedUnit_eq_comap`. On the torus,
Galois equivariance identifies the inertia condition in
`IntegralPointModel.mem_range_iff` with the condition on the field of
definition of each affine coordinate. The integral coordinate conditions
then coincide. `integral` extracts the implication needed at Frobenius.
