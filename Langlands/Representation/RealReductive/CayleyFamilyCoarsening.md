# Coarsening along restricted roots

Let $S$ be a parabolic pair with split component $\mathfrak a_S$. Given any family of restricted roots $\alpha_i$, `exists_coarseningAt_of_roots` gives a point $H$ such that the split component of $P=S.\mathrm{coarseningAt}(H)$ is exactly $K=\bigcap_i\ker\alpha_i$ inside $\mathfrak a_S$.

`rootHyperplaneIntersection` defines $K$ as a submodule of the initial split part. `exists_coarseningAt_splitPart_eq_map` expresses the equality of split parts in the ambient algebra by mapping $K$ along the inclusion.

Indeed, only finitely many weights have nonzero root space. The kernels of their nonzero restrictions to $K$ cannot cover $K$, by `Subspace.exists_eq_top_of_iUnion_eq_univ`. Choose $H$ outside this union. The Lie centralizer of $H$ is the sum of the weight spaces with weight vanishing at $H$, by `lieAdEigenspace_eq_iSup_rootSpace`. Every element of $K$ centralizes all those spaces by the choice of $H$. Conversely, each $\alpha_i$ has a nonzero weight vector centralized by $H$. The definition of `coarseningAt` makes every element of the coarser split component centralize this vector, forcing $\alpha_i$ to vanish there.

`zeroLeviParabolic_splitPart_eq_span_normals` identifies the relative split component inside the zero Levi of $P$ when $\mathfrak a_P$ is cut out in $\mathfrak a_S$ by trace pairing with vectors $C_i$. It equals the span of those vectors. The defining projection of `zeroLeviParabolic` kills each $C_i$ by trace orthogonality and positivity. Conversely, decompose a relative split vector along their span and its orthogonal using `isCompl_orthogonal_involutionTraceForm`. The orthogonal remainder lies in $\mathfrak a_P$ and is killed by the projection onto that space, so it vanishes.

Finally `zeroLeviParabolicInnerParameter_eq_zero_of_span` puts that span in the image of the kernel of any exponent killing all $C_i$. This gives zero inner exponent. These arguments generalize the split-line calculation of `RealCartanInverseCayleyInduction` and use the same hyperplane avoidance as `StandardFace.rootSpace_eq_iSup_restrictRoot`. No independence or choice of signs is required.
