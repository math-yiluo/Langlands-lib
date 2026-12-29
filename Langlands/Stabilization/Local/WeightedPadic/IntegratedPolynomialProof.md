# Polynomial integration and inversion of the weighted trace

`integratedPolynomial` proves [IntegratedPolynomialStatement](IntegratedPolynomial.md).
The argument uses finite interpolation in the space of evaluation rows,
then computes the trace on one block and applies the [Fourier series
theorem](../Schwartz/FourierSeriesProof.md).

## Passing the finite set of frequencies through integration

Write $\chi_y(z)=\texttt{phase}\ y\ z$. Fix a compact set $C$ and take its
finite frequency set $A$ from `CompactPolynomial`. For any test $f$ supported
in $C$, write $T_z=P.\mathrm{integrated}(dg,z,f)$. We want a linear map
sending the row $r_z=\sum_{y\in A}\chi_y(z)e_y$ to $T_z$, where $e_y$ is
the indicator of the singleton $\{y\}$ in $\Lambda$.

`PolynomialIntegration.polynomial` checks the necessary relations. Suppose
$c$ is a finitely supported family on the torus such that
$\sum_z c_z\chi_y(z)=0$ for every $y\in A$. Fix $v\in V$. At each $d$ the
corresponding relation holds among the vectors
$$
  f(d)\,\rho_z(d)\bigl(P.\mathrm{origin}(z)v\bigr).
$$
Indeed, at a point where $f(d)\ne 0$, substitute the polynomial expansion
on $C$ and sum first over $z$ for each frequency. Where
$f(d)=0$, every summand vanishes.
These functions of $d$ are `Hecke.actionIntegrand` simple functions of
finite-measure support. Applying `AlgebraicIntegral.integralLinear` to their
relation gives $\sum_z c_z T_z v=0$. This works for every $v$ and requires
no regularity of a chosen family of pointwise polynomial coefficients.

In `interpolate`, the maps $p(c)=\sum_z c_z r_z$ and $q(c)=\sum_z c_z T_z$
satisfy $\ker p\subseteq\ker q$. Descend $q$ to the quotient by $\ker p$,
identify this quotient with the range of $p$, and extend the resulting
linear map to all scalar functions on $\Lambda$. The extension $F$ takes
values in `finiteRankEnd V` and satisfies $F(r_z)=T_z$. Hence $F(e_y)$ gives
the desired finite-rank coefficient at $y\in A$. This form of interpolation
also works if the rows span a proper subspace of the functions supported in
$A$.

## One block for a test

`compress` uses the compact topological support of $f$ for $C$. The sum of
the ranges of the finitely many coefficients is finite-dimensional.
`CoversFinite` gives a block with inclusion $j:H\to V$ whose range contains
that sum. Compose each coefficient with a linear left inverse of $j$ to
obtain $R_y:V\to H$. Then
$$
  T_z=jU_z,\qquad U_z=\sum_{y\in A}\chi_y(z) R_y.
$$
In `factors`, precomposition with $j$ and passage to continuous linear maps
on the finite-dimensional $H$ both preserve this expansion. Continuity of
all the phases gives continuity of $z\mapsto U_zj$ in operator norm. The
block can depend on $f$ and works for every $z$.

## Scalar numerator and Fourier inversion

By the definition of the twisted distribution, the weighted character is
the finite-rank trace of $T_z W_z$. In `trace_block`, apply
`FiniteRankEnd.trace_eq_of_factorization` with maps $U_z W_z$ and $j$.
The restriction identity `HasBlockWeights` gives $W_zj=jW_H(z)$, so
$$
 J(z)=\operatorname{tr}_H(U_zW_z j)
     =\operatorname{tr}_H((U_zj) W_H(z)).
$$
Write $B_x$ for the coefficients of the block weight numerator and $d(z)$
for its denominator. `numerator` distributes the product and the linear
trace over both finite sums. For each $y\in A$ and $x$ in the support of
$B$, add the singleton with value $\operatorname{tr}_H((R_y j) B_x)$ at
$y+x$ to a finitely supported scalar function $N$. Evaluation is linear,
so coincident frequencies contribute their sum. The identity
$\chi_{y+x}=\chi_y\chi_x$ gives
$$
  J(z)=d(z)^{-1}\sum_k \chi_k(z)N(k).
$$

`smooth_sum` lifts each phase to the exponential of $i$ times a real linear
form in the chosen finite family of coordinates. The numerator and
denominator are smooth in these coordinates, and the nonvanishing
hypothesis gives smoothness of the reciprocal. Finally on the full lattice
with additive probability Haar measure $\sigma$, the analysis clause of
`Schwartz.fourierSeries` gives rapid decay of
$c_y=\int J(z)\chi_{-y}(z)\,d\sigma(z)$ and the equality `series c = J`.
Its synthesis clause gives absolute summability of the positive-phase
series at every point. The construction assumes the specified restriction
of the global weight and nonvanishing of the block denominators throughout
the torus.
