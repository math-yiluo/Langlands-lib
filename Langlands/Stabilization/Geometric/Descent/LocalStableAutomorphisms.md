# Rational realizations of local stable components

The ambiguity in the stable Jordan decomposition in Arthur, *A stable
trace formula II. Global descent formulas*, §1 p. 14, is an action of a
product over $v\in S$. The construction here addresses the automorphisms
of the descendant underlying that action.

For the component of the local product indexed by $k$, let $H_v$ denote
its group at $v$ and write $C_v$ for the full centralizer of $x_v$ in
the quotient. A `LocalDescendant` identifies $H_v$ with the preimage of
$C_v^\circ$ under the local central extension. Its `stablePairs` is the
subgroup of
$$\prod_{v\in S}(C_v/C_v^\circ)(F_v)\times
  \prod_{v\in S}\operatorname{Aut}_{F_v}(H_v)$$
consisting of pairs satisfying `RealizesComponent` at each place. The
realization laws give the subgroup property. Multiplication of the
second coordinates is composition, with the right factor applied first.
`stableTransform` applies them to tuples of rational points and respects
identity and multiplication by functoriality on sections.

Assuming `StableAutomorphismStatement` and quasi-splitness of all $H_v$,
`stableProjection` onto the first factor is surjective by choosing a
realization at each place. Without those assumptions, every element of
the kernel acts by a geometrically inner automorphism at every place,
by the innerness test for a trivial component. These assertions concern
the local product, leaving the global orbit in (2.9) separate.
