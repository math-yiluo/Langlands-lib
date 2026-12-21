# Quadratic tests on Gram kernels

For scale $T$, exponent $s$, real factor $K$ and natural power $p$,
`concentrationCoeffs` chooses finite coefficients $c$ giving the height
expansion of the $p$th power of `heightConcentration` with $n+1$ subdivisions.
The choice exists by closure under powers in `heightShiftAlgebra` and the
finite expansion of a vector in a span.

For a kernel $A$ and a height shift $u$, `gramTest` forms
$$
  \sum_{y,t}\overline{c_y}c_t A(y,t+u).
$$
`concentrationGram` consists of kernels for which this sum tends to zero
for every $u$, along `atTop.curry atTop`. In other words, for each tolerance,
all sufficiently large $T$ work with all sufficiently large $n$ depending on
$T$. Linearity in the kernel gives a complex submodule, and addition of
shifts proves stability under translations of the second argument.

`not_mem_concentrationGram` rules out membership for a Gram kernel of
vectors $v_y$ satisfying $\langle w,v_y\rangle=\chi_y(s)$ for one fixed $w$.
For $u=0$ the test is the squared norm of $\sum c_y v_y$. Its pairing
with $w$ is one by normalization, so Cauchy–Schwarz prevents decay.

For a single Weyl integral with integrable coefficient,
`HeightIntervalChart.gramTest_planeEntry_le` bounds the test by integrating
the absolute coefficient times the product of the absolute height sums
at the plane parameter and its permuted reflection, with the extra
absolute shift character at that reflection. This follows by integrating
the finite double sum, using constant norms of individual characters on
vertical planes and `weylHeightTest_conj` to factor the integrand.
