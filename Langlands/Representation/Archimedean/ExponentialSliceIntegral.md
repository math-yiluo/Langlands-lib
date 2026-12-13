# Regular integral formula for the exponential slice

Fix a Harish-Chandra class group, Haar measure, and a point $a$ where the image
and kernel of $\operatorname{Ad}(a)-1$ are complementary. `regularExponentialSlice`
is the set of fixed Lie algebra elements $Z$ such that $a\exp Z$ is regular.

`IsHarishChandraCasimirEigenDistribution.exists_regularExponentialSliceIntegral`
assumes a conjugation-invariant Casimir eigendistribution with eigenvalue
$\lambda$ and a smooth Haar representative $\theta$ on the regular locus that
is a class function. Given any additive Haar measure on the fixed algebra, there
are a linear chart identification $L$ and a distribution on a neighborhood of
zero invariant under the infinitesimal fixed adjoint action. It satisfies the
constant quadratic equation with eigenvalue $\lambda$ plus the slice density
potential at zero for $L$. On tests supported in `regularExponentialSlice`,
its density for the chosen measure is
$$
\sqrt{\rho_L(0,Z)}\,\theta(a\exp Z),
$$
where $\rho_L$ is `fixedExponentialSliceDensity`. The identity only concerns
these tests. It makes no claim about a function representing the distribution
across the singular set.

The proof uses the orbit factor from
`exists_normalizedExponentialSlice_radialCasimir_eigen` and chooses the chart
measure by transporting the product of the given measure with Euclidean orbit
volume. `NormalizedConjugationIntegral` then gives a positive scalar times the
unweighted formula on the slice, since regularity and the class function are
constant on conjugacy classes. The infinitesimal invariance of the factor and
`exists_exponentialSliceSquareRootDistribution_quadratic_eigen` yield the
quadratic equation after multiplying by the half-density and shrinking the
domain. Restricting the distribution and multiplying a test by the half-density
keep its support in the regular patch. Finally, scaling by the reciprocal of
the chart scalar preserves both equations by linearity and cancels the scalar
in the integral.
