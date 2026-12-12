# Contracting scalars of an inducing representation

This module derives the part of the square-integrability criterion used to exclude products with several segments in Zou, Proposition 3.16. It combines the normalized induction model of `ClosedSemidirect` with the coefficient estimate in `KPInducingScalarBound`.

For a nonzero intertwiner into normalized induction, `functional_of_induction` evaluates its image at the identity. Right translation shows that this evaluation map is nonzero. Composing with a linear form that detects a nonzero value gives a functional invariant under the upper radical by covariance. It descends to ordinary coinvariants. A Levi element acting by $\alpha$ on the inducing representation has eigenvalue $\delta^{1/2}(g)\alpha$ on this functional under precomposition.

`strict_bound` applies `exists_kpBlockIwahoriContractions` inside the intersection of a vector stabilizer, the kernel of the twisting character and the neighborhood from `diagonal_nhds`. Monotonicity of the block valuations gives weak contraction. `disjoint_powers` and `factor_unique` supply separation and uniqueness. In the estimate of `Jacquet.strict_bound_of_coinvariant_functional`, the index equals $|\delta^{-1/2}(g)|^2$ by `norm_closedInverseHalfCharacter_sq`. Cancelling leaves $|\chi(g)\alpha|<1$.
