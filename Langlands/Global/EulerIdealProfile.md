# Euler expansion of an ideal profile

`Langlands.Global.IdealCount.EulerIdealProfileStatement` gives a common
expansion for values on rational tuples and for masses. This internal
arithmetic statement is designed for `TorusIdealSumStatement`. It isolates
the multiplication of local ideal expansions from the calculation of any
particular orbital integrals.

Let $K_i$ be a finite family of number fields. For a tuple $J$ of nonzero
integral ideals, `inBox J t` means that the rational tuple
$t\in\prod_i K_i^\times$ belongs to $\prod_i J_i$, viewing each $J_i$ in
$K_i$. Write $m(J)=\prod_i (N J_i)^{-1}$ for `boxMass J`. This convention
assigns mass one to each full integral ring and mass reciprocal to the
additive index to its subideals.

For each $v$ an arbitrary index set $A_v$ labels boxes $J_{va}$ with signed
real coefficients $d_{va}$. At distinct $v,w$ require $J_{va,i}$ and
$J_{wb,i}$ to be coprime for all $a,b,i$. Suppose that the inner series
are summable and
$$
\sum_v\sum_{a\in A_v}|d_{va}|m(J_{va})<\infty.
$$
On integral rational tuples put
$$
H(t)=\prod_v\left(1+\sum_{a\in A_v}d_{va}\mathbf 1_{J_{va}}(t)\right)
$$
and set $H(t)=0$ on other rational tuples. Products here denote Lean `tprod`.
The conclusion supplies a family of nonzero fractional ideal tuples $I_z$
and real coefficients $c_z$ with `idealProfile I c t` equal to $H(t)$ for
every $t$, and a convergent mass series satisfying
$$
\sum_z c_z\prod_i (N I_{z,i})^{-1} =
\prod_v\left(1+\sum_{a\in A_v}d_{va}m(J_{va})\right).
$$
The formulas arise by choosing a finite set of corrections and a box at
each chosen index. Coprimality identifies intersections with products of
ideals. The absolute norm is multiplicative, giving the same coefficients
in the mass series. The statement requires no uniform bound on the number
of boxes at an index.
