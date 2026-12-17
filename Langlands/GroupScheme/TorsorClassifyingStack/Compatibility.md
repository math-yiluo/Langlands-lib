# Compatibility of the local coordinates on overlaps

Let $P$ be the torsor of a `Solution` for a descent datum $D$ on
$f_i:U_i\to X$. The goal of `Solution.iso` is to identify the canonical
descent datum of $P$ with $D$. Its components are the equivariant
isomorphisms of `TorsorClassifyingStack.Local`.

Fix $a:Z\to U_i$ and $b:Z\to U_j$ with $f_i\circ a=f_j\circ b$. For an
arbitrary further map $t:T\to Z$, `test_proj` identifies a point of the
restriction along $a$ by its two pullback coordinates. Applying `hom_pre`
and projecting through the composition comparisons then gives `send_test`.
It says that transporting the projected point along the refined overlap
has the same result as applying the original transition over $Z$ and
projecting to $P_j$.

For the canonical datum, `canonical_compare` uses Mathlib's formula for
`DescentData.ofObj`. Composing the canonical transition with the comparison
on the second side cancels an isomorphism with its inverse, leaving the
comparison on the first side. After projection this gives `canonical_proj`,
so the two lifts related by the canonical transition give the same point
of $P$.

`Solution.square_test` applies `component_eval_left` on both sides to such
lifts of a common point. The two values come from the same family and
therefore agree under transport. By `send_test` this is the projected
compatibility square. `Solution.square` takes as test scheme the total
scheme of the iterated restriction on the first side and uses its universal
point. Equality after projection to $P_j$ determines an arrow into the
restriction along $b$ by `hom_ext_projection`. This proves `Solution.comm`
after removing the universe lift on morphisms. Reinstating the groupoid
isomorphisms gives the claimed isomorphism via `DescentData.isoMk`.
