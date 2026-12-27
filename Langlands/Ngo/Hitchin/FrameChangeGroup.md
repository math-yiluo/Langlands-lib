# Pulling back the coefficient group of a framed torsor

In the rigidification of Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §4.5.6 and Proposition 4.5.7, one may work with the group already
specialized to a family of curves. This module derives the comparison
with the description using one pullback of the original group. It uses
only the formal behaviour of pullbacks and changes of action.

Let $G$ be a group scheme over $S$, let $C\to S$ be a scheme over $S$,
and let $L$ take tests over $B$ to tests over $C$ with compatible marks.
`MarkedTests.coefficientComparison` compares framed torsors for $G_C$ on
$L$ to those for $G$ on $L$ followed by composition with $C\to S$.
On each fibre it uses `FramedTorsor.changeGroup` for the canonical
isomorphism $(G_C)_{L(V)}\cong G_{L(V)}$. The inverse group isomorphism
gives a quasi-inverse. Both leave the frame unchanged.

For a map of tests, the two composites of isomorphisms of the pulled-back
groups agree by [`Patch.BaseChange.group_square`](../../GroupScheme/TorsorPatchBaseChange.md),
which checks the pullback projections. Changing group twice
compares with changing along the composite by a map acting identically
on the torsor scheme, and pulling back a change of group has the same
property. Thus these comparisons respect the pulled-back frame and give
the isomorphism of objects required for `MarkedTests.Comparison`.
