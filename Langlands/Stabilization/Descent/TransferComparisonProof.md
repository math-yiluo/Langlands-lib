# Proof of the comparison in adelic classes

`transferComparison` proves `TransferComparisonStatement`, the cohomology
and product implication in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.6.10 (3)–(5), pp. 869–871. The proof is a
direct calculation from the hypotheses of the statement, using the
definitions of `CoeffComplex` in
`Langlands.Stabilization.TwistedElliptic.TotalZero` and results of Mathlib.

## The two classes and the pairing values

The private lemma `project_pair` shows $[x]=q_1([y])$ in `E.H0`. By
definition of the quotient it suffices to write $x\cdot q(y)^{-1}$ as the
total boundary of a pair. Take the pair $(1,t_1)$, with $t_1$ the element
`t` of the statement. Its boundary has

- first coordinate trivial, since `E.A` is a subsingleton;
- middle coordinate $\sigma\mapsto\sigma(t_1)/t_1$, which is
  $x_{-1}(\sigma)/q_{-1}(y_{-1}(\sigma))$ by the first coordinate
  hypothesis;
- last coordinate $g(t_1)$, which is $x_0/q_0(y_0)$ by the second
  coordinate hypothesis, because `D.C` is a subsingleton and so
  $y_0=1$.

Applying $p$ to $[x]=q_1([y])$ and using the hypothesis $p\circ q_1=s$
gives $p([x])=s([y])$.

## The product of the local $\Delta_{II}$ ratios

Write $a_v=\prod_r\prod_{w\mid v}\chi_{r,w}$ for the assumed limit of
$II_v$. Interchanging the products over base places and root orbits
(`Finset.prod_comm`), and combining for each orbit $r$ the products over
the places lying above each base place (`Finset.prod_fiberwise`), gives
$\prod_v a_v=\prod_r\prod_w\chi_{r,w}=1$ by the product hypothesis.
Continuity of finite products (`tendsto_finsetProd`) then shows that
$\prod_v II_v$ tends to $1$.

## The formula for $\delta$

By continuity of multiplication and inversion in $\mathbb C^\times$, the
eventual factorization of the ratio tends to
\[
 1\cdot\bigl(p([x])^{-1}\,s([y])\bigr)\cdot\prod_{v\in T}\omega(h_v).
\]
Since $p([x])=s([y])$, the middle factor is $1$, so this limit is
$\prod_{v\in T}\omega(h_v)$. The factorization holds eventually along the filter
(`Tendsto.congr'`), so the ratio itself tends to this product. The filter
is nontrivial, and uniqueness of limits (`tendsto_nhds_unique`) gives
$\delta=\prod_{v\in T}\omega(h_v)$.
