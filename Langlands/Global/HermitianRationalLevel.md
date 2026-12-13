# Rational levels with compact support at the finite places

Let $V$ be a finite-dimensional rational vector space. Give its real and finite adelic scalar extensions their module topologies. For compact sets $K$ and $L$ in these extensions, `finite_rational_levels` proves that only finitely many $x\in V$ have both $1\otimes x\in K$ at infinity and $1\otimes x\in L$ at the finite places.

The proof uses a rational basis. Pair each real coordinate, mapped into the infinite adeles, with its finite coordinate. These continuous maps take the compact box to a compact set of adelic vectors. On rational points they give exactly the principal vectors in those coordinates. Apply `PrimitiveAdelicHeight.finite_inter_rational_range` and pull back by the injective principal vector map composed with the basis coordinates. This gives `hasFiniteLevelSupport_rational` for any injectively indexed family whose nonzero weights have finite components in $L$.

For a finite-dimensional rational algebra $B$ with involution $\sigma$, `rationalLevels` is the kernel of $\sigma-1$ on $B$. The functions `realLevel` and `finiteLevel` are the two scalar-extension maps on this subspace. The real map is injective and its values are symmetric for the extended involution.

`rationalWeight_eq_zero_of_chartLevelSum` specializes the comparison in `HermitianLevelSum` to this countable family. It uses the preceding compactness argument for local finiteness. For a symmetric quadratic value function and a skew linear parametrization, the normalized chart test and compact level test of that comparison force every weight to vanish if the chart sums are uniformly bounded over positive dilations and all real modulations. The bound is a hypothesis.
