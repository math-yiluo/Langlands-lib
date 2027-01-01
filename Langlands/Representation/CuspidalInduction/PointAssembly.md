# Separation and addition of the point images

`CuspidalInduction.discrete_gap` uses the segment hypothesis `HasArcs` from [Discrete](Discrete.lean). If $P_y\ne 0$ everywhere on the segment, the image of the given arc is discrete as a subset of the support. The image is preconnected by continuity. By `IsPreconnected.isDiscrete_iff_subsingleton` the two endpoint images must agree, contradicting injectivity. This argument uses no compact-set bound on the support. In `separated_of_discrete`, inserting the resulting zero operator in $P_zP_yP_x=P_zP_x$ gives orthogonality.

For a `SeparatedFamily`, `recover_point` proves

$$P_x\left(\sum_y a_y\right)=a_x$$

by induction on an algebraic direct sum. On a single summand the assertion is idempotence or orthogonality. Consequently `addPoints` is injective. Its range equals `generated.toSubmodule` since every sum lies there and the range contains each active fiber. This gives `point_equivalence`, which extends the [internal sum argument](FiberSum.lean) to possibly proper generated spaces. It also shows that $w\mapsto(P_x w)_x$ has finite support on $W$, since these are exactly the coordinates of the inverse applied to $w$. There is no such assertion here for a general vector of the ambient space.

`point_action` conjugates the representation on $W$ by this linear equivalence. Equivariance of the projectors identifies its $gx$-entry with $\pi(g)a_x$. `smooth_via_generated` takes an open subgroup fixing the ambient image of a vector and uses equivariant injectivity to see that it fixes the vector. It works for both direct sums in [the orbit decomposition](OrbitDecomposition.md).
