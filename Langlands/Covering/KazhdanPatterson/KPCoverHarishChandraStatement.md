# Harish-Chandra class for finite central covers

`KPCoverHarishChandraStatement` concerns a linear real reductive group
$G$ of inner type and a finite central cover $p:E\to G$. With the lifted
exponential charts `R.coverChartedSpace p hp`, the covering group is of
Harish-Chandra class in the sense of `IsHarishChandraClass`.

Concretely, the radical of its tangent Lie algebra is the centre, the
component group is finite, the complex adjoint action is inner, and the
derived subgroup of the identity component has finite centre. Innerness
here means that each complex adjoint map is a finite product of
exponentials of adjoint Lie algebra operators.

This criterion extends `RealReductiveGroup.isHarishChandraClass` using
the Lie algebra and adjoint identifications for lifted exponential charts
and the finite kernel of the covering. Its purpose is to apply the
regular character theorem to representations of the group at infinity.
