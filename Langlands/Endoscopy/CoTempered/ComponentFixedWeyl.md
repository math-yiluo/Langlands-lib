# Fixed Weyl cells in an alternating sum

This is an internal fixed-cell version of the
[Jacquet cancellation argument](../../Group/RelativeWeylJacquetWeighted.md)
for the component trace in the comparison of AGIKMS, Appendix B.
It uses the Coxeter system of the original finite Weyl group.

Let $a$ be an involution of the simple indices and $\theta$ a length
preserving group automorphism carrying $s_i$ to $s_{a(i)}$. Let $J$ be
an $a$-stable inducing subset. These are the conditions in `FixedWeyl.Diagram`.
For a set $S$ of **removed** indices, `representatives` selects the
$\theta$-fixed members of $D(J,S^c)$, the minimal double coset
representatives. Write $K(w,S)=\operatorname{simpleImage}(w,S^c)\cap J$,
$w_*$ for `longestRep cs J`, and $p$ for `cut cs J`, the complement of
the associated simple subset. The automorphism fixes $w_*$ and $a$ preserves
$p$ by `Diagram.longest` and `Diagram.cut_stable`.

For any complex function $F$ of a Weyl element and a simple subset,
`alternating_sum` proves

$$
\sum_{aS=S}(-1)^{o(S)}
  \sum_{\substack{w\in D(J,S^c)\\ \theta w=w}} F(w,K(w,S))
=\sum_{\substack{aS=S\\p\subseteq S}}(-1)^{o(S)} F(w_*,K(w_*,S)),
$$

where $o(S)$ counts orbits of $a$ in $S$.

Interchange the sums. For fixed $w$, minimality is equivalent to minimality
on the left for $J$ and containment of $S^c$ in the right ascents of $w$.
For a left-minimal $w\ne w_*$, the
[longest survivor criterion](../../Group/RelativeWeylLongestSurvivorProof.md)
gives a right ascent $i$ whose conjugate reflection is not simple in $J$.
If $\theta w=w$, the same holds for $a(i)$. Adding this orbit to $S$
changes neither minimality nor $K(w,S)$. `cancel_pair` pairs stable sets
missing the orbit with those containing it and uses the increase of the
orbit count by one. The argument includes singleton orbits.

For $w_*$ the right ascents are the
[associated subset](../../Group/RelativeWeylAssociatedIndexing.md), so
minimality holds precisely when $p\subseteq S$. This proves the formula.
