# Local Schwartz continuity of the Weyl integrand

`Langlands.RealReductive.localCartanOrbitalContinuity` proves
`LocalCartanOrbitalContinuityStatement R` for every real reductive group $R$.
Under inner type, topological connectedness and $G={}^0G$, fix a theta-stable
Cartan algebra $\mathfrak h$ and the three compatible measures. On the regular
part of a fixed small ball, the differences of Weyl integrands for $g_k$ and
$f$ are smooth and tend uniformly to zero with every finite set of initial
Fréchet derivatives whenever $g_k$ tends to $f$ in the given Schwartz seminorms.
The estimate allows approach to any root wall inside the ball.

## Normalized integral and group hypotheses

The model for the analytic estimate is Wallach, *Real Reductive Groups I*
(1988), §7.4.10, printed pp. 249–250. The formulas on p. 249 reduce the
normalized integral to the compact Cartan of a Levi. The theorem on p. 250
gives continuity in weighted derivative seminorms. Here the weight exponent
zero suffices.

`of_weight` assembles `invariantIntegralRegularityReduction` with the compact
Cartan test estimates and extension, Schwartz approximation, the parametric
compact Cartan theorem, continuity of the constant term and Levi reduction.
It uses a premise of regular orbital weight integrability for all groups in
the given universes. `of_regularity` applies the resulting regularity theorem
as described below.

This intermediate argument uses the Library interfaces for connected real
points. The local tactic `replay_local_regularity` applies the proof
transformation of [InnerOrbitalExtension](InnerOrbitalExtension.md) to
`of_weight`, including its analytic inputs and the exponential chart argument.
It replaces the connected-real-points hypothesis by `InnerOrbital.DenseInner`.
The three corresponding proofs supply inner type, polynomial density from
any component, and preservation of the new hypothesis under passage to the
Levi. Lean checks the transformed proof terms in `of_dense`. Topological
connectedness and inner type give `DenseInner` by `InnerOrbital.of_connected`.
The remaining weight premise follows from `regularOrbitalWeightIntegrableReduction`
and `regularOrbitalIntegralTemperedReduction`, using the regular orbital
constant term, its continuity and the elliptic weight estimate on Levi groups.
Only regularity of invariant integrals is used here. No orbital vanishing or
cusp condition is imposed.

## From the cover to a ball in the algebra

Choose a positive system $P$. As $G={}^0G$, every Cartan direction belongs
to the Lie algebra of the zero group. Choose a linear section $s$ of
`cartanZeroToCartan` and write $e(X)$ for the cover exponential of $sX$.
Its base is $\exp X$, and its root characters are $\exp(\alpha(X))$.
`small_regular` chooses a radius $\delta>0$ with $|\alpha(X)|<2\pi$ for all
$\alpha\in P$ on the ball. There a regular direction maps into the regular
set of the cover. The proof works on the open intersection $U$ of the ball
with the preimage of that set and restricts to the required directions at
the end.

Choose extensions $F_k$ of the normalized integrals of $f-g_k$ smooth on the
imaginary regular set. Put $H_k=F_k\circ e$. By `chart_smooth` these functions
are smooth on $U$. By `chart_word` each directional word applied to $H_k$
equals the corresponding cover derivative of $F_k$ along the word mapped
by $s$. Its norm is uniformly bounded on $U$ by a constant times a finite sum
of the mixed Schwartz seminorms of $f-g_k$. This sum tends to zero.

## Restoring the full absolute discriminant

Write $W_f$ for `weylOrbitalExp`, $\Delta$ for the cover Weyl denominator
and $\epsilon_R$ for the real-root sign. On $U$, `factor_eq` gives
$$
 \overline{\Delta(e(X))}\, H_k(X)
 = \epsilon_R(\exp X)\bigl(W_f(X)-W_{g_k}(X)\bigr).
$$
Indeed, the absolute convergence clause permits subtraction under the
quotient integral, and $|\Delta(e(X))|^2=|D(\exp X)|$ by
`norm_weylDenominator_eq_sqrt_abs_discriminant`. The conjugate denominator
is smooth on the whole algebra by the exponential formulas. The sign is
locally constant with values $\pm1$ on $U$ by continuity and nonvanishing
of the real-root product there.

`basis_bound` controls each Fréchet derivative in operator norm by evaluating
it on the finitely many tuples of basis vectors. `signed_mul` applies the
Leibniz bound, using compactness of the closed ball to bound the sum of
binomially weighted norms of derivatives of the conjugate denominator. A
local change of sign preserves derivative norms. Taking a finite intersection
of eventual estimates gives simultaneous convergence through order $N$.
