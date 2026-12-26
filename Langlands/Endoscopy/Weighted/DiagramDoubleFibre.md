# Partition by lifts of a doubled restricted root

This calculation in the based root datum gives the multiplicity and
lattice sums used to group normalizer factors for Mœglin–Waldspurger
I.6.3(13). Let the twist preserve the base. Write $r$ for the restriction
of an ambient root and suppose $2r$ also occurs.

For a lift $b$ of $2r$, `parts` collects all possible summands of $b$
when it is expressed as a sum of two roots over $r$.
`DiagramAdjacentPair` supplies such a decomposition $b=a+c$ with both
Cartan entries equal to $-1$. Any possible summand $x$ satisfies
$\langle b,x^\vee\rangle=1$. If $x$ differed from both $a$ and $c$,
the two contributions would each be nonpositive. Thus `parts_eq`
identifies exactly two summands. Their coroots sum to $b^\vee$.

The positive column sum on the fibre over $r$ permits at most one
entry $-1$ outside the diagonal. This proves `neighbour_unique` and
ensures different lifts have disjoint sets of summands. Transitivity
of the twist on that fibre translates one summand to any given root,
so `parts_cover` gives a partition.

`double_sums` counts the partition and sums both lattice labels over
it. The fibre over $r$ has twice the cardinality of the fibre over
$2r$, and the two root sums agree, as do the two coroot sums. Since
each cardinality is the minimal period of any lift, `double_period`
proves the period equation used in `DiagramRootOrbit`.
