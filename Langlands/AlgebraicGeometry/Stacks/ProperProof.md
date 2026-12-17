# A homeomorphism criterion for proper Deligne–Mumford stacks

`Langlands.AlgebraicGeometry.Stacks.properDMHomeomorphismStatement`
proves `ProperDMHomeomorphismStatement` from [Proper](Proper.md).
That statement isolates the geometric implication used at the end
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition
4.15.1, p. 86. The proof here is derived from the topology on stack
points and density of rational points on schemes.

Let \(\alpha:F\to G\) be a morphism of Deligne–Mumford stacks over an
algebraically closed field \(k\). Assume \(F\) proper, \(G\) separated
and locally of finite type, and \(\alpha(k)\) an equivalence of
groupoids. Then \(f=|\alpha|\) is a homeomorphism and \(G\) is proper.
The only fibre on which the proof invokes the equivalence is the one
over the identity of \(\operatorname{Spec} k\).

## Closedness and surjectivity

By [ClosedImages](ClosedImages.md), properness of \(F\) and
separatedness of \(G\) make \(f\) closed. On a locally finite type
smooth presentation of \(G\), the inverse image of the range of \(f\)
is therefore closed. Each \(k\)-point of the presentation belongs to
it by essential surjectivity of \(\alpha(k)\). `closed_of_rational`
shows that a closed subset containing all rational points of a locally
finite type \(k\)-scheme is the whole scheme. Indeed, a nonempty open
complement would contain a rational point by
`ClosedRationalPoints.exists_rationalPoint_mem`. Since the presentation
covers \(|G|\), this proves `PointGeometry.surjective`.

## Reflecting isomorphism and proving injectivity

For \(\xi,\eta\) over a locally finite type \(k\)-scheme \(V\),
`reflect_locus` proves
\[
  \operatorname{locus}(\alpha(\xi),\alpha(\eta))
  \subseteq \operatorname{locus}(\xi,\eta).
\]
By [DiagonalLocus](DiagonalLocus.md), the left side is the image of
a locally finite type map \(a:W\to V\) on which the images of the
families are isomorphic. The right side is closed by separatedness
of \(F\). Pull that closed set back to \(W\). At each rational point
of \(W\), naturality of \(\alpha\) identifies the comparison with an
isomorphism between images under \(\alpha(k)\). Full faithfulness
lifts this isomorphism, placing the rational point in the closed
inverse image. Since \(W\) is locally of finite type over \(k\),
density applies again. Using the chart \(W\) ensures that the
isomorphism itself can be evaluated over \(k\).

`PointGeometry.injective` represents two points of \(|F|\) on a
locally finite type smooth presentation \(U\) of \(F\). Equality of
their images gives a [common refinement](PointRefinement.md) with
an isomorphism in \(G\). Its two maps to \(U\) define one map to
\(V=U\times_k U\). The marked point thus maps into the target
isomorphism locus for the two restrictions of the presenting family
along the projections. The inclusion above places it in the source
locus as well. A witness for membership there gives equality of the
original classes in \(|F|\).

## The two conclusions

`isHomeomorph_pointsMap_iff` turns closedness and bijectivity of
the continuous map into the homeomorphism assertion. By
[AtlasImages](AtlasImages.md), the finite type source has compact
point space. Its continuous surjective image \(|G|\) is compact,
so the locally finite type presentation of \(G\) can be restricted
to a finite type presentation. Surjectivity persists after every
change of base, so `PointGeometry.universallyClosed` descends
universal closedness from \(F\) to \(G\). Together with separatedness
and the Artin stack structure from the Deligne–Mumford hypothesis on
\(G\), this proves properness. The Artin stack structure needed for
\(F\) already comes from its properness.
