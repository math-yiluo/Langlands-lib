# Recovering the wall coefficient from symmetric orbit limits

`Langlands.Endoscopy.Weighted.Unramified.wallNormalization` proves
[`WallNormalizationStatement`](WallNormalization.md). Put $d=D.\mathrm{poleOrder}(f)$.
The proof first shows that $d$ is the unique natural exponent with a limit
at every orbit point and a nonzero limit at some point. It then computes
the sum of the descended coefficients in one direction.

## The limit at the pole order

Since some coordinate of $f$ is nonzero at the origin,
[`RankOne.gradedOrder`](GradedOrderProof.md) gives a pole identity of order
$d$. In `orbitOrder_of_pole`, write $u$ and $P$ for its denominator factor
and vector of numerators. Thus $u(0)\ne 0$, some component of $P(0,-)$ is
a nonzero polynomial, and
$$
 P(t,\Delta(t,b))=t^d u(t) f(b).
$$
Fix an orbit point $p$. For $a$ sufficiently close to $1$ with $a\ne 1$,
`GradedOrbit` gives a $b$ with $\Delta(a-1,b)=z(p)$ and
$w(p,a)=T_p(f(b))$. Consequently
$$
 (a-1)^d u(a-1) T_p^{-1}(w(p,a))=P(a-1,z(p)).
$$
This identity holds eventually even though the witness $b$ can vary with $a$.
Apply [`RankOne.vectorLimit`](RankOneLimitProof.md) with both exponents equal
to $d$ and with $u(a-1)\to u(0)$. Continuity and linearity of $T_p$ give
$$
 \lim_{a\to 1,\ a\ne 1}(a-a^{-1})^d w(p,a)
   = T_p\!\left(\frac{2^d}{u(0)} P(0,z(p))\right).
$$
The factor $2^d$ comes from $(1+a^{-1})^d$ and is nonzero in characteristic
zero. By `RankOne.GradedOrder.exists_eval_ne_zero` the nonzero polynomial
component has a nonzero value somewhere over $F$. Surjectivity of $z$ gives
an orbit point with that value, and injectivity of $T_p$ preserves
nonvanishing there.

## Uniqueness

Suppose $i$ and $j$ satisfy `OrbitOrder` and $i>j$. At a point with
nonzero limit for $i$, multiply the convergent vector for $j$ by
$(a-a^{-1})^{i-j}$. This scalar tends to zero, so the limit for $i$ is
zero by uniqueness of limits on the punctured neighborhood of $1$.
This contradiction proves `orbitOrder_le`. Applying it in both directions
with the order $d$ proves the equivalence.

## Sum in one direction

Unpack `DescendedCoefficients` over the comparison field $L$, which may
differ from $F$. The split expansion, compatibility of the restriction
maps and `PoleComparison` give $x=\mathrm{rootSum}\ s\ \rho_0$ by
[`rootRefinement`](RootRefinementProof.md). Write $x_j=c y$ by the line
hypothesis. The given natural order $k$ with $k=\mathrm{wt}(x_j)$ equals
$d$ by the equivalence. Hence $d=c\,\mathrm{wt}(y)$ in $\mathbb R$. Since
$\mathrm{wt}(y)\ne 0$, this yields
$$
 \sum_{s(a)=j}\rho_0(a)=x_j=\frac{d}{\mathrm{wt}(y)}\,y.
$$
No sign assumption on $\mathrm{wt}(y)$ enters the division.

## Source correspondence

Arthur, *The local behaviour of weighted orbital integrals*, §3,
pp. 237–238, (3.2)–(3.4), uses the largest Laurent pole with a coefficient
nonzero somewhere on the orbit times the radical. The proof above gives
the vector criterion under the stated coordinate hypotheses. The source is
`arthur-1988-local-behaviour-weighted-orbital-integrals`, SHA-256
`f8e6bb69531616bbb36b6170397a638ca5b9d0ee7eae42dc6bcc15412765e589`.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.4(1)–(2), p. 192, first restricts the coefficients and then sums them
over the positive multiples of an indivisible root. This is the identity
for $x_j$ used here. II.1.5, pp. 194–196, uses that identity to compare
singularities of root products. The theorem concerns the coefficient in
this comparison and leaves the limit of the weighted integrals outside
its scope. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`,
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
