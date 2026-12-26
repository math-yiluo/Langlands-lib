# The leading Laurent exponent of the rank-one orbit vectors

`arthurRhoLaurent` proves `ArthurRhoLaurent`, the analytic comparison
between the largest Laurent exponent in Arthur's prescription and `rhoArt`.
The source is James Arthur, *The local behaviour of weighted orbital
integrals*, Duke Math. J. 56 (1988), §3, printed pp. 237–238, where the
scalar before (3.4) is defined by the largest exponent $k$ with a
coefficient that is nonzero at some point of the unipotent class times the
opposite radical. The Lean proof is a direct calculation with meromorphic
orders at $z=1$.

Throughout, $K$ is a nontrivially normed field of characteristic zero,
$m\ne0$ is an integer, $k$ is a natural number and

$$
D(z)=z^m-z^{-m}.
$$

## The simple zero of $D$

`ArthurRho.meromorphicOrderAt_zpow_sub_zpow_neg` shows that
`meromorphicOrderAt D 1 = 1`. Both $z\mapsto z^{\pm m}$ are analytic at
$1$ because $1\ne0$, so $D$ is analytic at $1$ and $D(1)=0$. From
`hasDerivAt_zpow` the derivative at one is

$$
D'(1)=m\cdot 1^{m-1}-(-m)\cdot 1^{-m-1}=2m ,
$$

which is nonzero since $K$ has characteristic zero and $m\ne0$. Mathlib's
`AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero` then gives analytic
order one, and `AnalyticAt.meromorphicOrderAt_eq` turns this into meromorphic
order one.

## Dividing by $D^k$

`ArthurRho.meromorphicAt_and_order_of_clear` takes $f,g\colon K\to V$ with
$g$ analytic at one and $D(z)^k f(z)=g(z)$ on a punctured neighbourhood of
one. Since the order of $D$ at one is finite, `D` has no zeros on a
punctured neighbourhood of one
(`meromorphicOrderAt_ne_top_iff_eventually_ne_zero`). On the intersection
of the two punctured neighbourhoods,

$$
f(z)=\bigl(D(z)^k\bigr)^{-1}\, g(z).
$$

The right side is meromorphic at one, as a product of the meromorphic
function $(D^k)^{-1}$ with the analytic function $g$, so $f$ is meromorphic
by `MeromorphicAt.congr`. By `meromorphicOrderAt_congr`,
`meromorphicOrderAt_smul`, `meromorphicOrderAt_inv` and
`meromorphicOrderAt_pow`,

$$
\operatorname{ord}_1 f=-(k\cdot 1)+\operatorname{ord}_1 g
=-k+\operatorname{ord}_1 g
$$

in $\mathbb Z\cup\{\top\}$.

## The three conclusions

In `arthurRhoLaurent` the lemma is applied, for each $t\in M$ and
$v\in N$, to $f_{t,v}=$ `ArthurRho.orbitVector N ν Λ φ (t u t⁻¹) v` and the
analytic extension $g$ supplied by the hypothesis, with $g(1)=c(t,v)$.

* Meromorphy is the first part of the lemma.
* The pole index. The order of the analytic germ $g$ is nonnegative
  (`AnalyticAt.meromorphicOrderAt_nonneg`). If it is $\top$, then so is
  the order of $f_{t,v}$; `untop₀` gives $0$ and the pole index is
  $0\le k$. If it is an integer $n\ge0$, the order of $f_{t,v}$ is $n-k$
  and the pole index is $\max(k-n,0)\le k$. This covers $k=0$ and germs
  that vanish identically near one.
* The exact order. If $c(t,v)\ne0$, then $g(1)\ne0$, so
  `meromorphicOrderAt_eq_int_iff`, applied with $g$ itself as the
  nonvanishing factor, gives $\operatorname{ord}_1 g=0$. Hence
  $\operatorname{ord}_1 f_{t,v}=-k$.

For the pair $(t,v)$ with $c(t,v)\ne0$ given by the hypothesis, the pole
index is $(-(-k))^{+}=k$, so $k$ lies in `ArthurRho.poleIndices M N ν Λ φ u`.
Every element of this set is the pole index of some $f_{t,v}$, hence at
most $k$; this is `IsGreatest`. Finally `IsGreatest.csSup_eq` identifies
the supremum in $\mathbb N$ with $k$, and unfolding `rhoArt` gives

$$
\operatorname{rhoArt}=k/\omega(\check\beta).
$$

The hypothesis $\omega(\check\beta)>0$ of the statement is not used in this
calculation: the last identity is an equality of real quotients whatever
the sign of the denominator.
