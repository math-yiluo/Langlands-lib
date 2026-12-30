# Polynomial growth of regular torus integrals

`regularTorusGrowth` proves `RegularTorusGrowthStatement`. This is the
estimate for the torus fibres in the reduction of the Fourier orbital
density bound in `OrbitDensityBoundReduction`. The proof derives it from
simultaneous diagonalization, compactness of height balls and finiteness
of rational Cartan classes. For a closed representation of matrix size
$d=N+1$ the chosen exponent is $d+1$.

Write $H$ for `rationalHeight` attached to the given representation.
Fix a regular point $x$ and its stabilizer $T$. Take $C$ and $\ell$ from
`TorusGrowth.coordinates`. The subset $U=\{u\in T:H(u)\le C\}$ is compact
by `isCompact_rationalHeight_le` and closedness of the stabilizer. In
particular its measure for the given Haar measure $\mu_x$ is finite.

For arbitrary rational $k,g$ put $f(t)=ktk^{-1}g$. If $w(f(t))$ and
$w(f(s))$ are both nonzero, then both heights are at most $R$. The identity

$$
f(s)^{-1}f(t)=(g^{-1}k)s^{-1}t(g^{-1}k)^{-1}
$$

and the conjugation estimate for the coordinates give
$\ell_i(t)-\ell_i(s)\le H(f(s)^{-1}f(t))\le 2R$. Differences bounded by one
in absolute value in every coordinate force $s^{-1}t\in U$. Since
$\|w\|\le R$ pointwise, `TorusGrowth.integral_bound` gives

$$
\left\|\int_T w(ktk^{-1}g)\,d\mu_x(t)\right\|
\le 5^d\mu_x(U) R^{d+1}.
$$

The coefficient is independent of $k$ and $g$. Use `cartans` to choose
finitely many representatives $x$. For any regular $z$, some conjugation
by $k$ carries one of these stabilizers to the stabilizer of $z$.
`CoherentMeasures` identifies their pushforwards to the ambient group.
Applying this identity to the continuous function $u\mapsto w(ug)$ gives
the required integral on the stabilizer of $z$. Take a common upper bound
of the finitely many coefficients and increase it to at least one.
