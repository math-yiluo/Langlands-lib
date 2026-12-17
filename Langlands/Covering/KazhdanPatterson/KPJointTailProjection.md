# Simultaneous invariants at the outside places

`kpJointTailFixed_iff` concerns a product of groups acting on a complex inner product space by bounded linear operators. For a vector with continuous orbit map, invariance under all one-coordinate insertions is equivalent to invariance under the whole product. Truncating an element to an increasing net of finite subsets converges in the product topology. Induction on the finite subset gives the fixed-vector equality for each truncation. Continuity and uniqueness of limits give the desired equality.

For an isometric group action $\tau$ on a Hilbert space, write $F$ for the orthogonal projection to the fixed subspace. `kpJointTailSpace` intersects that subspace with $M$. Assume $M$ is invariant and the indicated projections exist. If $P$ projects to $M$ and $X$ is this intersection, `projection` gives $P_X=PF$. Indeed, the inverse action is adjoint to the action, so $P$ commutes with each translation. Thus $PFx$ belongs to the intersection. The error is a sum of two terms orthogonal to the intersection, which characterizes the projection.

A bounded operator $B$ commuting with all the translations has adjoint commuting with them as well, by the inverse formula. Hence $B$ commutes with $F$ (`commute`). Apply this also to $P$. Moving the projections and using $F^2=F$ proves `compression`,

$$P_X B P_X = F(PBP).$$

This internal Hilbert space argument allows the outside projection in a two-sided compression to be supplied by a single Haar average in the product integral.
