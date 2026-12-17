# Closed images and descent of universal closedness

These results follow from the test-scheme topology on stack points
and the definitions of separatedness and universal closedness in
`Stacks.Proper`. Let \(\alpha:F\to G\) be a strong transformation
over \(S\), and write \(f=|\alpha|\).

## Closed images

`PointGeometry.closedMap` assumes \(F\) proper and \(G\) a separated
groupoid stack. To show that \(f(Z)\) is closed for \(Z\) closed in
\(|F|\), test it against an object \(\eta\) over \(T\). Consider the
subset `incidence α η Z` of \(|F_T|\) consisting of classes with a
representative \((R\to T,\xi,r)\) satisfying
\[
  \mathrm{pt}(\xi,r)\in Z,\qquad \alpha(\xi)\simeq \eta|_R .
\]
The first condition uses the point in the original \(|F|\).

`incidence_image` identifies the projection of this subset to \(|T|\)
with the inverse image of \(f(Z)\) under the map given by \(\eta\).
Indeed, an isomorphism as above gives equality of points in \(|G|\).
Conversely `refine_eq` realizes such equality by a common refinement,
which becomes a test over \(T\) via the map to the representative
of \(\eta\). Naturality of \(\alpha\) gives the required isomorphism
on the refined test.

For a fixed test \((R\to T,\xi)\) of \(F_T\), `incidence_test` computes
the inverse image in \(|R|\) as
\[
  (\mathrm{pt}\,\xi)^{-1}(Z)
  \ \cap\ \operatorname{locus}(\alpha(\xi),\eta|_R).
\]
The forward inclusion uses a common refinement **over \(T\)** with
the representative witnessing incidence, so the two pullbacks of
\(\eta\) agree up to canonical isomorphism. Conversely a lift witnessing
membership in the locus gives a representative over \(T\) by composition
through \(R\). Both sets in the intersection are closed, the second
by `locus_closed` for \(G\). Thus incidence is closed on every test.
Universal closedness of \(F\) makes its projection closed, as required.

## Descent

For \(B\to S\), `baseMap` acts on representatives of \(|F_B|\) by
\(\alpha\) and keeps the marked scheme point. Naturality ensures that
it respects the generating relations. If \(G\) is a groupoid stack
and \(f\) is surjective, `baseMap_surjective` gives surjectivity over
\(B\). For a representative over \(B\), first lift its class over
\(S\), then take a common refinement in \(G\). The refinement maps to
\(B\) through the chosen representative, and the restricted source
object gives a lift over \(B\).

`universallyClosed` uses continuity on each test and commutation with
the projections to \(|B|\). A closed set in \(|G_B|\) has the same
projection as its closed inverse image in \(|F_B|\) by surjectivity.
Thus universal closedness of \(F\) implies that of \(G\).
