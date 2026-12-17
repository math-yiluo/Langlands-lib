# Smooth presentations and compactness of stack points

This module derives the relation between compactness and finite type
from the definition of a smooth presentation in terms of algebraic
spaces over test schemes. The argument uses the common refinements
of `PointRefinement` and the open subspaces of `OpenSubspaceGeometry`.

## Images on a test scheme

Let \(\xi\) over \(U\) and \(\eta\) over \(T\) be objects of \(F\).
A scheme chart \(P\) of their point fibre over \(T\) has a structure
map \(q:P\to T\). Yoneda also gives a map \(p:P\to U\), called
`chartMap`, and an isomorphism of the two restrictions on \(P\).
Consequently \(p\) and \(q\) give the same class in \(|F|\) at each
point of \(P\). For a surjective chart, `chartMap_lift` pulls the
chart back along any section over a scheme \(Z\) and lifts a given
point of \(Z\). The pullback equation ensures that the lift has both
prescribed images in \(U\) and \(T\).

For groupoid fibres and a surjective chart, `preimage_image` gives,
for any \(O\subseteq |U|\),
\[
  (\mathrm{pt}\,\eta)^{-1}\big((\mathrm{pt}\,\xi)(O)\big)
  = q\big(p^{-1}(O)\big).
\]
For the left-to-right inclusion, refine an equality of points to an
isomorphism on a common scheme, giving a section to which the lifting
argument applies. The reverse follows from the isomorphism on \(P\).
In a smooth presentation, \(q\) is smooth and surjective. Its openness
and the test formula prove `presentation_open`, and lifting along \(q\)
gives `presentation_surj`. Conversely, taking \(O=|U|\) shows that
surjectivity of `pt ξ` implies surjectivity of \(q\) for a surjective
chart (`surjective_of_chart`).

## Restricting the presentation

Suppose \(j:V\hookrightarrow U\) is open. `restriction` sends the
point fibre of \(j^*\xi,\eta\) into the algebraic space representing
the original point fibre. This map is monic by injectivity on sections.
`mem_restriction` characterizes its range by factorization of the map
to \(U\) through \(V\), equivalently by containment of its image in
\(j(V)\). On a scheme test \(P\) the range thus pulls back to the open
subscheme \(p^{-1}(j(V))\). `restriction_open` verifies the pullback
by identifying the corresponding subfunctors.

The range therefore defines an open algebraic subspace representing
the restricted point fibre. Pulling back the original étale surjective
chart gives an étale surjective chart of this subspace. Its map to
\(T\) is smooth by restriction to an open, and is surjective whenever
`pt (pull j ξ)` is surjective, by `surjective_of_chart`. This proves
`restrict_presentation`.

## Passing between finite type and compactness

Over a compact base, a finite type presentation has compact domain by
quasi-compactness of its structure map. Its continuous surjective map
to \(|F|\) proves `compact_points`.

Conversely `finiteType_of_compact` assumes groupoid fibres, a
quasi-separated base, compact \(|F|\) and a locally finite type smooth
presentation. The images of affine open neighbourhoods of all points
of \(U\) form an open cover of \(|F|\). Choose a finite subcover and
take the union of the corresponding opens **in \(U\)**. This open is
compact and still maps onto \(|F|\), so the restriction is a smooth
presentation. Its structure map remains locally of finite type and
is quasi-compact since the domain is compact and the base is
quasi-separated.
