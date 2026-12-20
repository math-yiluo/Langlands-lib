# Integrating products of logarithms with polynomial minorants

`Langlands.Endoscopy.Weighted.logIntegrals` proves both clauses of
[`LogIntegralsStatement`](LogIntegrals.md). The estimate is derived from the
uniform negative moment and almost-everywhere nonvanishing in the third
clause of [`polynomialMoments`](PolynomialMomentsProof.md).

## A single small coordinate

In `logWeightBound` let $0<x_i\le B$ for $i\in\Omega$ and $\delta>0$.
The empty product is one, and there is no coordinate to trigger the cutoff.
Otherwise put

$$
n=|\Omega|,\qquad m=\min(1,\min_i x_i),\qquad
a=\frac{\delta}{2n},\qquad A=\max(B,a^{-1})^n.
$$

The lower bound `Real.neg_rpow_div_le_log` and monotonicity of the logarithm give
$-m^{-a}/a\le\log m\le\log x_i$. Also $\log x_i\le x_i\le B$
and $m^{-a}\ge1$. Hence each factor, whether signed or absolute, has
absolute value at most $\max(B,a^{-1})m^{-a}$. Multiplication gives

$$
|\operatorname{logWeight}(x)|\le A m^{-\delta/2}
= A m^{\delta/2} m^{-\delta}.
$$

Since $m$ is either one or an entry of the tuple,
$m^{-\delta}\le 1+\sum_i x_i^{-\delta}$. If $x_i\le t$ for some $i$,
then $m\le t$, so we can bound $m^{\delta/2}$ by $t^{\delta/2}$.
Taking the upper bound $m\le 1$ instead gives the unconditional estimate.
For the empty product use $A=1$.

## From polynomial bounds to integrable majorants

`logIntegralEstimate` chooses $\delta$ from `polynomialMoments` for the
field $F$ and the degree bound $D$, before fixing the coordinate space,
number of factors, Haar measure or compact set. Write $\nu=\mu|_K$,
a finite measure. For each $p_i$ the hypothesis `PolynomialMinorants`
gives a polynomial $r_i$ of degree at most $D$ with $\|r_i\|\le p_i\le B$
on $K$ and $\|r_i(y_i)\|\ge c>0$ for some $y_i\in K$.

Off the zero set of $r_i$, which is null, the negative exponent gives
$p_i^{-\delta}\le\|r_i\|^{-\delta}$ on $K$. Thus the common finite moment
bound $M$ for the polynomials also bounds the integral of each
$p_i^{-\delta}$. The nonvanishing assertion is essential for this comparison
because Lean evaluates the negative power of zero as zero. Finiteness of
$\Omega$ gives simultaneous positivity of all components almost everywhere.

For a measurable complex test $\varphi$ with $|\varphi|\le B$ on $K$,
write $I_p$ for `logIntegrand` with the chosen signs. The finite product
of measurable logarithmic factors makes $I_p$ measurable. The lemma
`log_majorants` uses the real function

$$
g_p = B A\left(1+\sum_i p_i^{-\delta}\right),\qquad
L=\max\bigl(1, B A(\mu(K)+n M)\bigr),
$$

where $M$ is written as a real number using `ENNReal.toReal`.
Integrating the finite sum gives $\int g_p\,d\nu\le L$. The pointwise
bounds imply $|I_p|\le g_p$ almost everywhere, proving integrability.
On the same set of full measure, whenever some $p_i(x)\le t$, we have
$|I_p(x)|\le t^{\delta/2}g_p(x)$.

## Variation

For two admissible families $p,q$, the integrands coincide wherever every
corresponding entry agrees. At any other point of $K$, an index of
disagreement satisfies both $p_i(x)\le t$ and $q_i(x)\le t$. The cutoff
estimate for each family and the triangle inequality therefore give

$$
|I_p-I_q|\le t^{\delta/2}(g_p+g_q)\qquad\nu\text{-almost everywhere}.
$$

This includes $t=0$, when positivity forces agreement almost everywhere.
Taking the norm of the integral of the difference gives the required bound
$2L t^{\delta/2}$. Only the constant depends on the number of factors and
on $K$. The exponent $e=\delta/2$ depends solely on $F$ and $D$.
