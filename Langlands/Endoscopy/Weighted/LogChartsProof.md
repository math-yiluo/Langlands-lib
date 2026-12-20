# Polynomial chart estimates and the realization of the unit

`Langlands.Endoscopy.Weighted.Unramified.logCharts` proves
[`LogChartsStatement`](LogCharts.md), the conjunction of
`LogChartBoundsStatement`, `LogChartEstimateStatement` and
`ChartRealizationStatement`. The first clause is proved directly. The second
combines it with the second clause of
[`logIntegrals`](LogIntegralsProof.md). The third combines the second with
`unitDescent` from [`UnitParabolicProof`](UnitParabolicProof.md). The two
reductions are stated separately as `logChartEstimate_of` and
`chartRealization_of`, with the inputs as hypotheses. The arguments follow the
outline on the page of the statement, after Arthur, *The local behaviour of
weighted orbital integrals*, §5–§6, and Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.2 and II.1.5.

## Bounds and Lipschitz constants for polynomials

`eval_bound_lipschitz` fixes $R\ge0$ and a polynomial $f$ in variables
indexed by $\sigma$. It gives $N,M\ge0$ such that for all points $u,w$ with
$\|u_i\|,\|w_i\|\le R$ for every $i$,

$$
\|f(u)\|\le N,\qquad
\|f(u)-f(w)\|\le M\delta\quad\text{whenever }\|u_i-w_i\|\le\delta\text{ for all }i.
$$

The proof is by induction on `MvPolynomial.induction_on`. A constant $a$
takes $N=\|a\|$ and $M=0$. A sum adds the constants. For $p\,X_i$, if $p$ has
constants $N,M$ then $N R$ and $M R+N$ work, using

$$
p(u)u_i-p(w)w_i=(p(u)-p(w))\,u_i+p(w)\,(u_i-w_i).
$$

The induction uses only the norm on $F$ and its multiplicativity.

For a chart $L$, the vector polynomial $P_{\omega,k}$ is evaluated at the
concatenated point $(z,x)$ of the parameter and integration coordinates.
`LogChart.eval_bind_elim` identifies the substituted polynomial
`bind₁ (Sum.elim (C ∘ z) X) (P ω k)` evaluated at $x$ with this evaluation.
`LogChart.vector_bound_lipschitz` fixes $b$. It gives one constant $N\ge0$
such that for $\|z-b\|\le1$, $x\in K$ and every $\omega$,

$$
\|P_\omega(z,x)\|\le N,\qquad \|P_\omega(z,x)-P_\omega(b,x)\|\le N\|z-b\|.
$$

Here the norms are the sup norms on $\kappa\to F$ and $J\to F$. Compactness
of $K$ gives a bound $R_K$ for its points, and the previous lemma is applied
with $R=\max(\|b\|+1,R_K)$. All coordinates of $(z,x)$ and $(b,x)$ are then
bounded by $R$. The coordinates of their difference are bounded by
$\|z-b\|$. A common constant for the finitely many pairs $(\omega,k)$ comes from
`Finite.exists_le`.

## The chart bounds

In `logChartBounds` let $b$ satisfy `Nonvanishing`. For each $\omega$ choose
$y_\omega\in K$ and $k_\omega$ with $P_{\omega,k_\omega}(b,y_\omega)\ne0$.
Let $m>0$ be the minimum of their norms ($m=1$ if $\Omega$ is empty). Take
$c=m/2$ and $B=\max(N,B_\varphi,1)$, where $B_\varphi$ bounds the test on
$K$. For $z$ near $b$ we have $\|z-b\|\le1$ and $N\|z-b\|<m/2$. For such $z$:

* `norms z ω` is the norm of a continuous function of $x$, hence measurable
  for the product Borel structure on $\iota\to F$.
* The minorant is $q=$ `bind₁ (Sum.elim (C ∘ z) X) (P ω k_ω)`. Its total
  degree is at most $D$ by the field `degree` of the chart. On $K$ its
  value is one coordinate of $P_\omega(z,x)$, so
  $\|q(x)\|\le$ `norms z ω x` $\le N\le B$.
* At $y_\omega$ the Lipschitz bound gives
  $\|q(y_\omega)\|\ge m-N\|z-b\|\ge m/2=c$.
* Suppose `norms b ω x` $\neq$ `norms z ω x`. The sup norm on $\kappa\to F$
  is ultrametric (`Pi.instIsUltrametricDist`), and in an ultrametric group
  $\|v-w\|=\max(\|v\|,\|w\|)$ when $\|v\|\ne\|w\|$
  (`IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm`). Hence both norms
  are at most $\|P_\omega(z,x)-P_\omega(b,x)\|\le B\|z-b\|$.

## The chart estimate

`logChartEstimate_of` assumes `LogIntegralEstimateStatement` and
`LogChartBoundsStatement`. For given $F$ and $D$ it takes the exponent $e$ of
the integral estimate, so $e$ depends only on $F$ and $D$. For a chart $L$
and a nonvanishing $b$, the chart bounds give $c$ and $B$. The integral
estimate on $K$ with the Haar measure of the chart gives $C$. Eventually in
$z$, `PolynomialMinorants` holds for the norms at $z$, so
the integrand is integrable on $K$. The same holds at $z=b$. The
alternative is the hypothesis of the integral estimate with
$t=B\|z-b\|$. Therefore

$$
\|\mathrm{value}(b)-\mathrm{value}(z)\|\le C(B\|z-b\|)^e=CB^e\|z-b\|^e .
$$

## The realization of the unit

`holder_of_mem_span` proves the following for a point $x_0$, a function $d$
and an exponent $e$. The functions $f$ with some $C$ satisfying
$\|f(a)-f(x_0)\|\le C\,d(a)^e$ near $x_0$ include the span of any set of such
functions. Zero takes $C=0$, sums add the constants, and a scalar $c$
multiplies the constant by $\|c\|$.

`chartFunctions_estimate` takes $d\ge0$ with $d\to0$ at one and a degree
$D$. Let $e$ be the exponent of `LogChartEstimateStatement` for $F$ and $D$.
Every element of the span of `chartFunctions d D` then has such a bound at one
with this $e$. For a generator $L.\mathrm{value}\circ b$ the bound
$\|b(a)-b(1)\|\le B\,d(a)$ forces $b(a)\to b(1)$. Composing with the chart
estimate at $b(1)$ gives the bound with constant $CB^e$.

`chartRealization_of` assumes `LogChartEstimateStatement` and
`UnitDescentStatement`. It proves the four clauses of
`WeightedDescent.Realizes (W.form W.top) shift d` as follows.

1. The top form is `W.form W.top` by definition.
2. `Descends` is `UnitDescentStatement` applied to `ParabolicRows`.
3. For `Estimate`, fix a generator $\gamma$ and an ambient Levi $h$.
   `InCharts` gives a degree $D$ and $g$ in the span of `chartFunctions d D`
   that agrees with the deformation sum in general position near one. It
   also says the deformation sum tends to $r_h(\gamma)$ along the general
   position filter at one. This filter is nontrivial. Otherwise the constant
   $1$ and the zero function would agree in general position, and
   `SeparatesConstants` applied to $0$ in the positive span would give
   $1=0$. The bound for $g$ and $d\to0$ give $g(a)\to g(1)$. Hence the deformation sum
   tends to $g(1)$ along the same filter, and uniqueness of limits gives
   $r_h(\gamma)=g(1)$. In general position near one,

   $$
   \|r_h(\gamma)-\mathrm{deformation}(a)\|=\|g(a)-g(1)\|\le
   \max(C,1)\,d(a)^e ,
   $$

   with $e>0$ from `chartFunctions_estimate`.
4. Each `shift a` is linear and sends the generators into `W.space`. So it
   maps their span `W.space` into itself (`Submodule.span_le`).

`logCharts` combines `logChartBounds`, `logChartEstimate_of` applied to
`logIntegrals.2`, and `chartRealization_of` applied to the resulting estimate
and `unitDescent`.
