# Component groups at a finite set of places

Arthur, *A stable trace formula II. Global descent formulas*, §1,
pp. 11–12 and 14, describes the ambiguity in the unipotent part of a
basis distribution by two finite groups. Take the quotient $Q=G/Z$,
a finite set $S$ of places and a tuple $x$ of representatives in the
specified local components of $Q$. Write $C_v$ for the full centralizer
of $x_v$ in that component. The groups are

$$
\prod_{v\in S} C_v(F_v)/C_v^\circ(F_v),\qquad
\prod_{v\in S}(C_v/C_v^\circ)(F_v).
$$

`LocalRationalComponents` and `LocalStableComponents` give these groups
on the invariant and stable sides respectively. They use the neutral
subgroup and affine quotient of `Components` over each completion. The
construction works for every tuple, including the semisimple tuples in
the descent formulas. Finiteness follows from the corresponding results
over each field. The orders are products of the local orders by counting
dependent functions on the finite set.

`LocalCentralizerPoints` is the product of the $C_v(F_v)$. Its inclusion
is injective because the centralizer inclusions are closed immersions.
The representing property on the base scheme at each place identifies
the image with the tuples commuting with $x$. The projection onto
`LocalRationalComponents` is surjective by choosing a representative at
each place, and its kernel consists of the tuples in the local neutral
subgroups.

`localComponentMap` embeds the rational group into the stable group
coordinatewise. Its image consists exactly of tuples of components that
admit a local section of the full centralizer above each coordinate.
Indeed, a rational component has a representative. Conversely, projecting
any tuple of such representatives gives a preimage. This criterion leaves
open the possibility of components without rational representatives.
No measures enter the comparison.
