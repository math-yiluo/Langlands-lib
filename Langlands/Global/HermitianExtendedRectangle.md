# Hermitian phase integrals on rectangles

`extendedRectangleTest T K U φ` is a real Schwartz test times the finite indicator of $T\times K\times U$. Here $T$ lies in the whole diagonal block, $K$ lies in the first isotropic coordinate, and $U$ is an additive subgroup in the second isotropic coordinate. Write `finiteHyperbolicPhase` for the inverse phase on the finite isotropic pair with zero diagonal coordinate.

This is the extension of the rectangle calculation of `HermitianPlaneRectangle` to an arbitrary nonempty finite diagonal block over a finite dimensional simple rational algebra in which nonzero elements are units. The kernel identity uses an involution of the second kind and a diagonal of symmetric units.

`planePhaseIntegral_extendedRectangle` factors each phase integral into a constant, an integral over $T$ and a hyperbolic character integral over $K\times U$. This follows from the splitting of the phase, uniqueness of additive Haar measure and product integration. If $U$ is compact and $K$ is measurable inside $U$, `norm_integral_character_cutoff` bounds the modulus of the last integral by that with $K=U$. This proves `norm_planePhaseIntegral_extendedRectangle`.

Suppose $T$ and $U$ are compact open and $φ$ has compact support. For a measure satisfying `IsPlaneKernelLimit`, `integral_extendedRectangle` proves the phase series identity on the rectangle for every compact $K\subseteq U$. For compact open $K$ this follows from the Wigner test identity. Approximate a general compact $K$ by compact open subsets of $U$ with pointwise converging indicators. The box with $K=U$ dominates the integrals as well as their series of absolute phase coefficients, so dominated convergence applies to both.
