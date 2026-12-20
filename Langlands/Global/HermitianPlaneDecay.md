# Graph decay for the extended Hermitian phase series

`planePhaseIntegral` is the integral of a test function against the inverse
of `adelicPlanePhase`, using the measure `planeHaar e` for a rational basis
$e$. The index is a symmetric rational unit. The estimate in
`hasGraphDecay_planePhaseIntegral` is for a finite-dimensional simple rational
algebra $D$ with an involution of the second kind and a nonempty finite
diagonal block together with a hyperbolic plane.

The proof extends the three-coordinate argument in `HermitianPhaseDecay`.
Assume measurability and integrability of the test and its Fourier transform,
Fourier inversion, and `HasOverlapBound` for both with the same constant and
finite displacements `planeDisplacements U`. These displacements have every
coordinate in a compact additive subgroup $U$ of the finite adelic algebra.
For a frequency $t$ the graph consists of pairs $(x,xt)$. A nonzero rational
point in the graph box would have a nonzero coordinate $u$ with both $u$ and
$ut$ in the one-coordinate box. Thus exclusion of `HasShortGraphVector`
gives the hypothesis of `norm_quadratic_integral_sq_le_of_overlap`.

Let $n$ be the real dimension of the skew space. Each algebra coordinate
has dimension $2n$ by `finrank_real_eq_twice_skew`. The dimension $m$ of the
extended real space is at least $6n$ because the diagonal block contains a
copy of the algebra. At radius $\delta r^3$ with $r\ge1$, the squared norm
bound is $2C(4/(\delta r^3))^m$. Since $3m\ge18n$, this gives the factor
$r^{-9n}$ needed for `HasGraphDecay`.

`summable_planePhaseIntegral_of_overlap` assumes in addition that every
nonzero element of $D$ is a unit, the diagonal coefficients are symmetric
units and the test is Schwartz–Bruhat in row coordinates. It uses
`planeFourier_properties` and `planeFourier_inversion_of_schwartzBruhat`
for the analytic hypotheses, retaining the two overlap bounds. With the
gap from `exists_graph_gap`, `summable_of_graph_decay` then gives absolute
summability over the frequencies.
