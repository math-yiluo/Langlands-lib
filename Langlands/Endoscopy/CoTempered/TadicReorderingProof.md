# Proof of the occurrence criterion

`Langlands.Endoscopy.CoTempered.tadicReordering` proves
[`TadicReorderingStatement`](TadicReordering.md).

`exponentSquare_reorder` proves $e(m+d^+)=e(m)+e(d)$. Induct on $d$.
A discarded segment has zero midpoint. Reflection negates the midpoint
and preserves the degree and length. Thus both operations preserve the
sum of squared exponents. The retained midpoints are positive after
reflection, so adding them to positive $m$ preserves positivity.

A head occurs as a subquotient by taking the entire invariant subspace
and the defining quotient map. Consequently a constituent of the product
of the heads occurs on the first side of the support identity. On the
second side it occurs in some reordered standard module $L(\sigma)$.
Triangularity there bounds its weight by $e(m+d^+)$. The weights of the
input heads give the claimed upper bound.

Now prescribe a central member $\sigma$ and take the head $\pi$ of
$L(\sigma)$. Temperedness, positivity, the ordering of $L$, and the
head property give the required standard data. Apply the support identity
in reverse. This gives a pair of constituents $\gamma',\pi'_0$ of the
input standards whose induction contains $\pi$. The coverage hypothesis
allows the upper bound just proved to be applied to that pair. Hence
$$
 e(m)+e(d)=w(\pi)
 \le w_0(\pi'_0)+w_{\rm GL}(\gamma')
 \le e(m)+e(d).
$$
Strict triangularity of each input forces $\pi'_0=\pi_0$ and
$\gamma'=\gamma$. Substitution gives occurrence in the product of the
specified heads.
