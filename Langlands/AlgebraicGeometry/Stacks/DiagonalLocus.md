# The locus of geometric isomorphism

For two objects \(\xi,\eta\) of a groupoid-valued pseudofunctor over
the same test scheme \(U\), `PointGeometry.locus ξ η` consists of the
points \(x\) admitting a lift \(w\) along some \(a:W\to U\) over the
base such that \(a^*\xi\simeq a^*\eta\). Both objects are restricted
along the **same** map. Under `IsSeparatedStack`, `locus_chart` proves
that the locus is closed and is the image of a locally finite type
map \(W\to U\) carrying such an isomorphism. `locus_closed` extracts
the closedness assertion.

## A scheme chart for the image

The argument first treats an algebraic space \(X\) proper over a
scheme \(S\). In `proper_chart` the locally finite type condition
supplies a surjective chart whose structure map is locally of finite
type, by composition with an étale map to \(S\). On points the chart
followed by projection to \(S\) is the scheme structure map. This
follows from terminality of the base presheaf and the comparison
between scheme points and points of the representable presheaf.

By `surjective_chartPointMap` the image of the chart in \(S\) is
exactly the image of \(|X|\). Universal closedness gives a closed map
on points, so this image is closed. For any test \(Z\to S\) with an
\(X\)-section the whole image of \(Z\) lies there, by applying the
same projection formula to the map given by the section.

## Applying separatedness

`IsSeparatedStack` models the comparison presheaf of \(\xi,\eta\)
by an algebraic space proper over \(U\). The chart just constructed
gives a comparison on its domain by Yoneda. The fibres are groupoids,
so that comparison is invertible. Conversely, a witness for membership
in the locus gives a section of the algebraic space over its test,
placing the marked point in the chart image. `down` and `adjust_comp`
transport the restriction between a test over \(U\) and the same
scheme viewed over the original base. These two inclusions identify
the locus with the closed image computed above.
