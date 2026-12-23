# Saturating the double-coset order under the outside involution

This internal construction applies to the parabolic support filtration in
the setting of AGIKMS, Appendix B. Let $Q$ and $P$ be subgroups of the
identity component $H$ preserved by a continuous involutive automorphism
$\theta$. On $Q\backslash H$ write $\tau$ for the induced homeomorphism.
Given any `Geometric.OrderedDoubleCosets Q P n`, let $U_j$ denote the open
union of its first $j$ orbits. `Saturation.opens` takes the increasing family
$X_j=U_j\cup\tau^{-1}U_j$. It runs from empty to full and is stable under
both right $P$-translation and $\tau$.

For the orbit $O_j$ with representative $Qw_j^{-1}$, `IsFixed` tests if
$Q\theta(w_j^{-1})$ belongs to $O_j$. The right action and preservation of
$P$ show that this is equivalent to overlap of $O_j$ and $\tau^{-1}O_j$.
At a fixed index `fixed_diff` gives $X_{j+1}\setminus X_j=O_j$, by
disjointness of the original orbits and invariance of $O_j$. Otherwise
`paired` uses the two opens
$$
U_{j+1}\cup\tau^{-1}U_j,\qquad U_j\cup\tau^{-1}U_{j+1}.
$$
Their union is $X_{j+1}$ and their intersection is $X_j$ since an extra
point of intersection would give an overlap. The involution exchanges
the two opens. The second occurrence of an exchanged pair gives a repeated
step, which the filtration permits.

`orderedFlag` applies this construction to the parabolic restriction of a
full representation realized by induction from $Q$. `models_of_order`
uses `models_of_opens` with the component automorphism of a stable Aubert
term. It requires the closedness and compact quotient hypotheses on $Q$,
the induced realization and outside vanishing formula, an embedding of the
labels covering every fixed index, and the requisite identifications at
the labeled grades. In particular it needs no separate ordering of pairs.
