# Prescribing labels on closed fibres

This module constructs the open subsets needed for the reduction of a torsor
in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 4.10.2.
The construction works for a general change of base and uses the component
labels of `NeutralMark`.

Let $Q$ be a torsor over $B$ and let $S\to B$ carry its labels with values in
an étale scheme $E/S$. After changing base to $B'$, suppose a closed subscheme
$D\hookrightarrow B'$ maps compatibly to $S$ and a map $D\to E$ is given.
On the restriction of the new torsor to $D$, the label and the prescribed
value agree on an open, since the diagonal of $E/S$ is open. Its complement
is closed even in the new torsor. Removing it gives the desired open.
`Mark.Matches` describes maps into this open by equality of the two labels
as morphisms. This follows by lifting to the diagonal and using injectivity
of a closed immersion on points.

`Mark.cut` packages this open into a `Cut`. Surjectivity over $D$ follows
by pulling the old restricted torsor back to $D$ and using the tautological
point there to obtain a point with the desired label. The criterion for a
translation to preserve membership follows from the corresponding property
of labels, using the compatibility of the point bijection for pullbacks
with the torsor action.

`Cut.inter` imposes finitely many restrictions. For disjoint images,
`Cut.surj` proves that the intersection still meets every fibre.
`Cut.range_inter` and `Cut.test` pull a test scheme back to each indicated
subscheme. The image of that pullback is precisely the inverse image of the
subscheme on points. This proves the membership and translation criteria
for arbitrary test schemes, assuming for the latter that all group elements
away from the indicated images belong to the specified subset.
