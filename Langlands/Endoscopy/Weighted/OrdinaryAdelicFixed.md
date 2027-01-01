# Rational adeles and fixed points of the cyclic torus

Consider ordinary charts $P_i$ over local fields $F_i$ with $n_i+1$ geometric
branches at each place. In `OrdinaryPlace.adeles` the local group is the
torus of the chart on $F_i$-points. Its level is the inverse image of the
ambient model's integral points under the given embedding. The target of
`extension` is the restricted product of the completed tori on all branches,
with the integral tests of the completed ambient models.

`fixedEquiv` identifies these rational adeles multiplicatively with the
fixed subgroup for the combined Frobenius on the target. The map at each
place puts the scalar extension of the given point on every branch. This
is the fixed subgroup before imposing any global degree condition.

## Proof

The affine coefficient comparison and injectivity of field extension on
affine points give injectivity of the scalar extension of the torus.
The torus is smooth by the maximal torus property and affine by the chart
data. `CompletedLie.group_fixed_iff` therefore identifies the fixed points
of the return map with the image of the rational points. A tuple fixed by
the cyclic shift is constant, with its first entry fixed by the return map
(`rotate_fixed`). This proves `cycle_fixed_iff`; evaluation at the first
branch gives injectivity of the diagonal extension.

Naturality of scalar extension moves the torus embedding before the change
of field. Descent of integral points of the ambient model then proves
`extend_level`. The cyclic test is the conjunction of the same condition
on all branches, so `diagonal_level` gives the original rational level.

This last equivalence carries the restriction at almost every place in
both directions. In particular, on choosing a rational preimage at every
place for a fixed tuple, its components are in the rational levels wherever
the original tuple is integral. This proves `extension_range`. Taking the
isomorphism onto the image of the injective extension gives `fixedEquiv`
and its coordinate formula.
