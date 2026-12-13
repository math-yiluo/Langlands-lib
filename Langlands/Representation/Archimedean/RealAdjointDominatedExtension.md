# Extension of invariant eigendistributions from the regular locus

`RealAdjointDominatedExtension` compares two infinitesimally adjoint-invariant distributions $T,W$ on an open subset of a finite-dimensional real Lie algebra with central radical. Fix a nondegenerate symmetric invariant bilinear form, and suppose $\Box T=cT$ for its Laplacian. If $W$ satisfies `HasDominatedTestConvergence` for additive Haar measure and the two distributions agree on tests supported in the regular locus, then $T=W$.

## The nilpotent set

Suppose first that the difference $U=T-W$ is supported within the domain on points with nilpotent adjoint action. Use the quadratic level $q$ of the derived projection, with nonzero derived algebra and nondegenerate Killing forms on the derived algebra and central quotient. This level vanishes on the adjoint nilpotent set and is nonzero almost everywhere. The defect $(\Box-c)W=(c-\Box)U$ vanishes off the zero level by locality of both parts of the Laplacian. The dominated cutoff estimate annihilates this defect after multiplication by $-q/4$. The injectivity theorem in `NilpotentRaisedDefect` therefore gives $U=0$.

## Descent

The proof proceeds by induction on dimension. For an abelian Lie algebra every point is regular. Otherwise both Killing form hypotheses above follow from the central radical condition. To establish the support hypothesis for the difference, take a point outside the adjoint nilpotent set. The centralizer of its Jordan semisimple part has strictly smaller dimension and again has central radical.

Use the weighted centralizer slice for $T$ with polynomial $X-c$, and factor $W$ in the same chart. Both weighted factors are invariant. The first inherits the eigen-equation, and the second inherits dominated convergence by restriction, normalized chart transfer, then multiplication of a test pulled back along the second projection by the slice weight and a fixed orbit test of integral one. Null sets pull back to null sets for product measure under this projection.

The slice regularity criterion gives agreement of the two weighted factors on regular tests. Induction gives equality everywhere on the slice. The weight is smooth and positive there, so removing it gives equality of the original factors. The product formula and the inverse chart transfer now show that the difference vanishes on a neighborhood of the chosen point.

## Application to densities

`isLocallyIntegrableRealTestDensity_of_quadraticEigen` applies this comparison to a measurable complex function zero outside the regular locus, representing $T$ on regular tests and locally bounded after multiplication by the square root of the absolute adjoint discriminant. Integrability follows from the inverse square root estimate. Regular cutoffs give infinitesimal invariance and dominated convergence holds by integration. This proves the integral formula for all tests on the domain.
