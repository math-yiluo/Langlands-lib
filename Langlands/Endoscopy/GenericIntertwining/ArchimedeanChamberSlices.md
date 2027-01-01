# Determination on Levi components by generic slices

For a generic position $k$ for $B$, `sliceCell` takes the whole Whittaker
subgroup $U$ as domain and equips it with Haar measure. Indeed $U$ is a
conjugate of a closed nilradical subgroup. The cell is generic for induction
from $B^{\mathrm{op}}$, whose opposite is $B$.

## Propagation in the identity component

`extend_connected` treats two continuous functions into a Hausdorff space.
Suppose equality at a point implies equality after right multiplication by
any member of the inducing subgroup of a pair $P$. If the functions agree
on the opposite radical, then they agree on the identity component. Restrict
$P$ to this connected group, which is of inner type. By
`ae_mem_range_oppositeCellMap` almost every element for Haar measure has
the same coset as an element of its opposite radical. The inclusions for
the radical and inducing subgroup follow from `componentPair_nilradical_map`
and `componentPair_inducing`. Thus equality propagates almost everywhere,
and continuity gives equality everywhere in the component.

## Comparison for one flag class

Let $P^{\mathrm{op}}$ be a standard face of $B$ and let $Q$ be `innerPair`
on the zero Levi $M$ of $P$. Suppose equality propagates by the zero Levi
$C$ of $B$ and by the inducing subgroup of $Q$. For a compact chamber
stabilizer $z$, assume equality on the slice $U k z$. Take $m\in M$ in
its class modulo $G^\circ C$. The comparison of representatives in
`ArchimedeanChamberRefinement` gives a compact chamber stabilizer $w\in M$
with $z^{-1}w\in C$ and $w^{-1}m\in M^\circ$.

For $t$ in the opposite radical of $Q$, `inner_radical_le` and generic
position at $kw$ give $u=(kw)t(kw)^{-1}\in U$. Thus for $n\in U$,

$$n^{-1}kwt=(u^{-1}n)^{-1}kz(z^{-1}w).$$

The assumption on the slice and propagation by $C$ give equality here.
Apply `extend_connected` in $M$ to the two functions of $t$ obtained by
left multiplication by $n^{-1}kw$. Evaluation at $w^{-1}m$ yields the
conclusion of `agree_on_class`, equality at $n^{-1}km$.
