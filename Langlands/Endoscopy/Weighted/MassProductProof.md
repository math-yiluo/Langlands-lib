# Positive mass for products of adjacent chamber factors

`massProduct` proves `MassProductStatement` from [MassProduct](MassProduct.md).
The argument uses the chart hypotheses of that statement to bound the
product of successive chamber ratios on a set of uniformly positive
measure, in the sense of [`PositiveMass`](PolynomialMass.md). The different
factors may use different coordinate spaces and different joint measures.

## One interval for a tail of parameters

For `factorMass`, let $h_b$ be the coordinate expression in `InChart`
and $L$ its fixed region of finite measure $\mu(L)$. Consider the measurable
sets

$$
A_{t,b}=\{y\in L\mid h_b(y)\notin [t^{-1},t]\}.
$$

Let $t$ tend to $+\infty$ in $\mathbb R$ and $b$ tend along $l$, using the
product filter. At almost every $y\in L$, the limit $a$ of $h_b(y)$ is
positive and finite. Since $t^{-1}$ tends to zero, eventually
$t^{-1}<h_b(y)$, and eventually $h_b(y)<a+1\le t$. Outside $L$ the
indicators vanish identically. The product filter is countably generated,
so `tendsto_measure_of_ae_tendsto_indicator` applies with dominating set
$L$ and limit set $\varnothing$. Thus $\mu(A_{t,b})$ tends to zero.
For any $\varepsilon>0$, `Eventually.curry` gives a fixed $M\ge 1$ with
$\mu(A_{M,b})<\varepsilon$ eventually in $b$.

The orbital exception $B_b=\{x\in D_b\mid r_b(x)\notin[M^{-1},M]\}$
is measurable. Its first-projection preimage therefore has joint measure
$\nu_b(B_b)$. By the chart identity, almost every pair over $B_b$ lies
over $A_{M,b}$ under the second projection. The second marginal bounds
$\nu_b(B_b)$ by $\mu(A_{M,b})$, as required.

## Retaining half the reference mass

For `productMass`, now let $\mu$ denote the reference measure, with
$E\subseteq K$ from `ProductChart`. Put $\delta=\mu(E)/2$ and let
$N$ be the number of factors. Apply `factorMass` to each factor with
tolerance $\delta/(N+1)$, obtaining intervals $[c_j,M_j]$. Eventually
all these estimates hold together. The union $A_b$ of the orbital
exceptions has measure at most $N\delta/(N+1)\le\delta$ under the
common marginal $\nu_b$.

Define

$$
S_b=\left\{z\in K\ \middle|\ \prod_j c_j\le W_b(z)\le\prod_j M_j\right\}.
$$

For almost every reference pair $(x,z)$ with $z\in E$, we have $x\in D_b$
and $W_b(z)=\prod_j r_{j,b}(x)$. If $x\notin A_b$, each factor is
between its two positive bounds, so multiplication gives $z\in S_b$.
This includes the empty product, with both bounds equal to one.

The lemma `measure_le_of_joint_cover` applies subadditivity to this cover
of the preimage of $E$ and gives

$$
\delta+\delta=\mu(E)\le\nu_b(A_b)+\mu(S_b)\le\delta+\mu(S_b).
$$

Only the preimage of the measurable set $E$ needs an equality of measures.
For both covering sets, `MeasurePreserving.measure_preimage_le` bounds the
outer measure of the preimage, so the argument needs no measurability of
$K$ or $W_b$. Cancelling the finite $\delta$ yields $\delta\le\mu(S_b)$,
with $\delta>0$ independent of $b$.
