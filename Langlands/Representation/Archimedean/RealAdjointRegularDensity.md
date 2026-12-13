# Extension of regular densities

Let $L$ be a finite-dimensional real Lie algebra with radical equal to its center, let $A$ be open in $L$, and fix an additive Haar measure $\mu$. Write $D$ for `realAdjointDiscriminant`, the absolute value of the characteristic coefficient defining the regular set.

`HasLocallyBoundedAdjointNormalization A v` asks that for each point of $A$ there be a neighborhood on whose regular points $\lVert v\rVert\sqrt D$ is bounded above. This condition includes neighborhoods centered at singular points.

For measurable complex $v$ vanishing on the singular set, `locallyIntegrableOn_of_boundedAdjointNormalization` gives local integrability on $A$. At regular points divide by the positive square root to obtain a local majorant $C D^{-1/2}$. The majorant and $v$ both vanish at singular points by the conventions on inversion and extension. Local integrability follows from `locallyIntegrable_inverseSqrtRealAdjointDiscriminant`.

`isLocallyIntegrableRealTestDensity_of_regularRestriction` uses this comparison to pass from regular tests to all real tests on $A$. Assume $T$ agrees with integration against $v$ on tests supported in the regular locus. Assume also that both $T$ and the distribution of $v$ are infinitesimally adjoint invariant and killed by the same nonzero polynomial in the quadratic operator of an invariant nondegenerate symmetric form. Subtract the distribution of $v$ from $T$. The difference retains both differential conditions and vanishes on regular tests. The uniqueness theorem `realAdjointDistribution_eq_zero_of_vanishingOn_regular` makes it zero. Thus $v$ represents $T$ throughout $A$.

This reduction separates the local size estimate from the distributional differential equations at the singular set. It is derived from the discriminant estimate and uniqueness, and assumes the equations of the extension.
