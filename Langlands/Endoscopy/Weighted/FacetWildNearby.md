# Moving to tame root values

This is a geometric step in comparing full fixers. Write \(v_a\) for the
root value at a position \(v\), with \(v_a=0\) for the toral coordinate.
The valuation grid is \(e^{-1}\mathbb Z\), where \(e>0\).
`Wild.Near` requires each difference \(v_a-v_b\) to lie in the closed grid
cell of \(w_a-w_b\). Thus any strict comparison of two shifted grid values
at \(v\) persists at \(w\), by testing the difference of the two grid values.
Ties may split.

Two consequences describe the change of depth.

* For `Near.closure`, suppose \(d-v_a\) is on the grid. Set
  \(s=d+w_a-v_a\). Translating the comparison for \(a,b\) by the grid
  element \(d-v_a\) gives the closed cell condition on \(s-w_b,d-v_b\)
  for every \(b\).
* For `Near.equal_cut`, let \(q_a\) be the least grid value with
  \(d\le q_a+v_a\). Take \(s=\min_a(q_a+w_a)\), including the toral
  coordinate. Any grid value satisfying its old bound satisfies the new one.
  A value strictly below its old bound has shifted value strictly below
  every \(q_b+v_b\). The strict comparison persists at a minimizing \(b\),
  so it fails its new bound as well.

For `Invariant.nearby`, let \(p\) be prime and \(v\) a position for
transport \(t\) whose shifts have denominators prime to \(p\). Assume
`Wild.Invariant R p v u` as defined in `FacetWildDirections`. In particular
\(v_a-u_a\) has denominator prime to \(p\) for every root in \(R\).
The change to \(w=v-\delta u\) respects the position equations because
transport preserves the root values of \(u\). Each pairwise grid condition
holds near zero by the floor and ceiling argument of `FacetNearbyProof`.
There are only finitely many pairs. For a common denominator \(M\) of
the \(u_a\), take \(m=pMn\) with \(n\) large and \(\delta=1/(m+1)\).
Then
\[
 w_a=(v_a-u_a)+\frac{m u_a}{m+1}.
\]
Both terms have denominator prime to \(p\). The changes \(w_a-v_a\) agree
wherever the corresponding \(u_a\) agree, including the toral coordinate.
