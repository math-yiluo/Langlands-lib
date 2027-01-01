# Entire Jacquet families for minimal real principal series

`minimalJacquetContinuation` proves `MinimalJacquetContinuation` for the given generic cell. If the inducing form $\mu$ is zero, the integrand vanishes for every parameter and every section. The zero family therefore gives the integral on the cone of depth zero and has constant scalar evaluations on every line.

Suppose $\mu\ne 0$. The zero Levi of the minimal pair $P$ is compact. By `finiteDimensional_of_minimal`, its irreducible unitary representation $\delta$ is finite-dimensional, so $\mu$ defines a nonzero continuous linear form. `GenericCell.smooth_of_minimal` gives `SmoothWhittaker` for this same form. The empty derivative word gives the continuity estimate on smooth vectors, and density gives nonvanishing there. For equivariance, a zero Levi element whose conjugate lies in $U$ belongs to the radical of $B$. It lies in the maximal compact, so the Cartan involution fixes it and puts it in the opposite radical as well. The two radicals intersect trivially.

Now `derivedJacquetConvergence` gives a common translated positive cone of absolute convergence for smooth Whittaker forms in the span of the Lie derivatives of $\mu$ on smooth vectors. This includes $\mu$ by the empty word. Applied to this bound, `derivedJacquetContinuation` constructs one family of Whittaker functionals by the weighted Jacquet integral argument. Its `EntireJacquet` conclusion gives agreement with the absolutely convergent integrals on a translated positive cone and entire scalar evaluations on flat families along every complex affine line.

The argument works on the selected cell also for disconnected groups. It uses no dimension bound on the space of all Whittaker functionals and no cuspidal continuation theorem.
