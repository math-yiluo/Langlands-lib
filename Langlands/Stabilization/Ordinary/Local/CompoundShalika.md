# Interpolation on a product of orbital germ spaces

Arthur, *A stable trace formula III*, §3, pp. 31–38, passes between
orbital test representatives and singular evaluations around (3.4)
and (3.7). The statement below extends the linear interpolation in
`ShalikaCoordinates` to a finite product, motivated by the passage to
compound forms in *A stable trace formula I. General expansions*, §6,
pp. 86–87. It is a consequence of the finite-dimensional germ hypotheses.

For each member \(w\) of a finite set \(W\), take an orbital test quotient
\(A_w\), a filter \(N_w\) of orbital indices and a subspace \(S_w\) of
the dual containing the finite-dimensional annihilator \(B_w\) of tests
with zero germ. Let \(g_w\) be a linear endomorphism of the dual with
image in \(B_w\) such that, for each test, the projected evaluation
\[
 p_w(i_w)=g_w(\mathrm{ev}_{i_w})
\]
agrees with evaluation on that test near the centre. This is `IsGerm`.
The element of \(S_w\) defined by this formula is `projectedRow`.

`CompoundShalikaStatement` gives \(n=\prod_w\dim B_w\) tuples \(b_k\)
from the local germ spaces and test tuples \(f_k\). Write
\[
 P_H(\gamma)=\sum_{k=1}^n H(b_k)\prod_w\gamma_w(f_{kw})
\]
for a multilinear form \(H\) on the \(S_w\).

* On the product of the \(B_w\), \(H(\delta)=P_H(\delta)\).
* On a neighborhood in the product filter, for every such \(H\),
  \(H(p(i))=P_H((\mathrm{ev}_{i_w})_w)\). This neighborhood can be
  chosen independently of \(H\).

Consequently a function \(r\) on the product of the orbital indices and
\(H\) have `splitGermValues` for the inclusions of the \(S_w\) exactly
when \(r(i)=H(p(i))\) near the centre. The split expression must give
both the nearby values of \(r\) and the values of \(H\) on the product
of the germ spaces. This equivalence leaves the diagonal identity for a
particular weighted form to be verified.
