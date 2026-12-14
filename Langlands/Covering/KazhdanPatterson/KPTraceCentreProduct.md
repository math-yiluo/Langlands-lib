# Comparing central integrals by finite sets of local translations

The goal is to use the same normalization for central integrals of many different
products of local functions. This argument uses a reference integrand $B$ on a
group $Z$ and compares another integrand $F$ to it. In applications to covering
groups, representatives in local coordinates can be ambiguous.

Let $I$ be finite, let $L_i$ be commutative groups, and let
$j:\prod_{i\in I} L_i\to Z$ be continuous. The condition `kpTraceCentreFactors`
means that for each $z\in Z$ there are $c\in\mathbb C$ and $y\in\prod_i L_i$
with
\[
 F(j(t)^{-1}z)=c\prod_i f_i(y_i/t_i),\qquad
 B(j(t)^{-1}z)=c\prod_i b_i(y_i/t_i)
\]
for every $t$. No measurable choice of $y$ or $c$ is needed.

For continuous compactly supported integrands and local functions, with the Haar
measures and countability assumptions in `kpTraceCentreFactors.integral`, one has
\[
  \Big(\prod_i\int b_i\Big)\int F =
  \Big(\prod_i\int f_i\Big)\int B.
\]
Indeed, integrate $\prod_i b_i(t_i)F(j(t)^{-1}z)$ in $t$ and $z$. Its support
is bounded by the product of compact sets obtained from the support of $F$, the
local supports of $b_i$ and their image under $j$. Fubini and left invariance
give the left side. For fixed $z$ the inner integral factors, and substituting
$t_i\mapsto y_i/t_i$ in each factor interchanges $f_i$ and $b_i$. Applying the
first computation again gives the right side.

`kpTraceCentreFactors.integral_finprod` treats restricted products over arbitrary
index sets. Assume that the two local families agree away from a finite set $S$,
that the reference integrals all equal one, and that both translated integrands
are products at common coordinates, shifted by $t$ only on $S$. The reference
values at the unshifted coordinates must be one outside a finite set for each
$z$. Splitting off the product outside $S$ gives the common scalar $c$ above.
Thus $\int F=(\prod_i^{\mathrm{fin}}\int f_i)\int B$, including the case of
vanishing local integrals.
