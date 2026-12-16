# Geometric fibres of the affine free locus

In `Langlands.AlgebraicGeometry.AffineFreeLocus`, the theorem `freeLocus`
proves `FreeLocusStatement`. It combines the quotient and graph results of
`AffineFreeLocusAction` with an argument on field-valued points. The argument
allows the rings, the group, and the separably closed field to lie in three
independent universes.

## The cover and its graphs

Choose the group `Shrink G` in the universe of the rings and identify it
with \(G\) by `Shrink.mulEquiv`. The lemma `effective` gives finiteness,
étaleness and surjectivity of the restricted map \(p\) over \(D(d)\).
It also exhibits the action relation, with projections given by target and
source, as the pullback of \(p\) along itself. Applying `graph_colimit`
gives a coproduct cocone in schemes indexed by the original group \(G\).
The component at \(g\) is the graph \(x\mapsto(gx,x)\), where the action
on points uses \(\rho(g^{-1})\) on functions.

## Lifting a point

For \(x:A\to K\) with \(K\) separably closed, `small_field_factor` writes
\(x=i\circ a\) with \(a:A\to L\) and \(i:L\to K\). Take \(L\) to be the
separable closure of the residue field at \(\ker x\). The residue field
maps to \(K\) by the universal property of the residue field, and
`IsSepClosed.lift` extends this map to \(L\). Thus \(L\) is separably
closed and belongs to the same universe as \(A\).

If \(x(d)\ne 0\), then \(a(d)\ne 0\), so `into_open` factors the associated
scheme point through \(D(d)\). In `exists_lift`, surjectivity supplies a
point of the source above its image. Mathlib's
`Scheme.exists_fac_of_etale_of_isSepClosed` lifts the map from
\(\operatorname{Spec} L\) through \(p\). Composing with the open immersion
into \(\operatorname{Spec} B\) gives a ring map \(B\to L\) extending \(a\)
by full faithfulness of the affine spectrum functor. Composition with \(i\)
gives the desired lift of \(x\).

## Comparing two lifts

For maps \(y,z:B\to K\) over \(x\), `unique_translate` first forms the
single map \(B\otimes_{\mathbb Z}B\to K\) sending \(b\otimes c\) to
\(y(b)z(c)\). Factoring this map by `small_field_factor` puts both lifts
over a common field \(L\). Their restrictions to \(A\) agree by injectivity
of \(i\), and the image of \(d\) is still nonzero.

The lemma `orbit_small` views these two maps as points of the restricted
source over the same point of \(D(d)\). Since the spectrum of a field is
connected, `connected_orbit` supplies a group element relating them.
Passing to ring maps and composing with \(i\) yields
\(y\circ\rho(g^{-1})=z\). The difference-ideal hypothesis gives freeness
by `free_ring`, so \(g\) is unique. This proves simple transitivity
without any assumption on the invertibility of the group order.
