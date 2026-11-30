# Component probes covering an affinoid probe of an analytic disjoint union

## Setting

`K` is a complete ultrametric field in universe `u`, `J` is a type in
an arbitrary universe `z`, and `A : J → K.CompatibleAnalyticCategory.{u,
max z v}` is a family of objects of the localized category of
compatible affinoid atlas presentations over `K`. The index type `J` is
not assumed finite or nonempty, and no Hausdorff or compactness
assumption is made on the spaces `A j`.

`fixedFieldCofan A`, defined in `GroundFieldDisjointUnion`, is the
coproduct cofan of the family in that category; it is obtained by
transporting the disjoint union of saturated presentations along the
localized saturation equivalence. `fixedFieldUnion A` is its point
regarded as an object of `SpaceOverField`, the category of analytic
spaces over varying fields, and `fixedFieldUnionInclusion A j` is the
`j`-th coprojection as an arrow `withField K (A j) ⟶ fixedFieldUnion A`
of `SpaceOverField` with identity field map.

Write `Q` for the localization functor on compatible presentations. A
`SemilinearAffinoidProbe` of an object `X` of `SpaceOverField`, defined
in `SemilinearAnalyticContinuity`, consists of a compatible
presentation `atlas` over the field of `X`, an index `chart` of its
atlas whose chart range contains the range of every chart, and a map
`inclusion` from `Q.obj atlas` to the space of `X` whose image under
the localized saturation functor is an affinoid domain embedding;
`arrow` is the inclusion as an arrow of `SpaceOverField` with identity
field map. `Cover U I` is the structure of
`SemilinearAffinoidProbeCover`: a family of probes of `X` indexed by
`I`, with arrows of `SpaceOverField` into the source of the probe `U`
that commute with the arrows to `X` and are jointly surjective on
points.

## Declarations

`UnionProbePiece A U`, for a probe `U` of `fixedFieldUnion A`, is the
structure consisting of

* an index `label : J`;
* a probe `probe` of the component `withField K (A label)`;
* an isomorphism `comparison` of `SpaceOverField` from
  `withField K (Q.obj U.atlas)`, the source of `U`, to
  `withField K (Q.obj probe.atlas)`, the source of `probe`;
* the equation `comparison_comm`: `comparison.hom`, followed by the
  arrow of `probe` and by `fixedFieldUnionInclusion A label`, is the
  arrow of `U`.

It records that the probe `U` of the union is, up to the isomorphism
`comparison`, a probe of one component included into the union.

`UnionProbeCover A U`, for a probe `U` of `fixedFieldUnion A`, is the
structure consisting of a natural number `size`, a
`Cover U (Fin size)`, and for every `i : Fin size` a
`UnionProbePiece A (cover.obj i)` of the `i`-th member of the cover.

`fixedFieldUnionProbeCover A U` is a `UnionProbeCover A U` for every
probe `U` of `fixedFieldUnion A`. It is chosen by `Classical.choice`
from the following construction, so no property of it beyond its type
is available.

1. Let `P` be the compatible presentation representing the point of
   `fixedFieldCofan A` under `localizedObjectEquiv`, and `P_j` the one
   representing `A j`. By `exists_iso_saturatedChartProbe` of
   `SemilinearAffinoidProbeNormalization`, `U` is isomorphic over the
   union to `saturatedChartProbe P i` for an index `i` of the atlas of
   the saturation of `P`.
2. `fixedFieldCofanIso A` identifies the localized saturation of `P`
   with the localization of the disjoint union
   `SaturatedAtlasPresentation.sigmaPresentation` of the saturations of
   the `P_j`. `SaturatedAtlasPresentation.localizedChartCover`, applied
   to this isomorphism and `i`, gives finitely many charts of the
   saturation of `P` contained in the chart `i` and covering it,
   each with an isomorphism of its localized chart domain onto the
   localized chart domain of a chart of the disjoint union, compatible
   with the inclusions into the ambient spaces.
3. `saturatedChartCover` of `SemilinearSaturatedProbeCover` turns the
   finitely many contained charts into a
   `Cover (saturatedChartProbe P i) (Fin size)`.
4. For each member, `SaturatedAtlasPresentation.sigmaChartComponent`
   gives an index `label`, a chart of the saturation of `P_label` and
   an isomorphism of localized chart domains compatible with the
   coprojection. The probe of the piece is
   `saturatedChartProbe P_label` at that chart. Composing the two
   chart-domain isomorphisms with the comparisons
   `saturatedChartProbeComparison` of the two probes gives an
   isomorphism between the images of the two probe sources under the
   localized saturation functor; since that functor is fully faithful
   it is the image of an isomorphism of the probe sources, and
   `comparison` is its image under `fixedFieldAnalyticInclusion K`.
   The equation `comparison_comm` is checked after applying the
   faithful localized saturation functor, from the compatibility
   equations of step 2 and of this step and from
   `map_fixedFieldCofan_inj`.
5. `Cover.transport` moves the cover of `saturatedChartProbe P i`
   along the isomorphism of step 1 to a cover of `U` with the same
   members, so the pieces of step 4 are kept.

## Scope

The module does not prove that the members of the cover are pairwise
disjoint, that a label occurs only once, or that `size` is minimal. It
gives no formula for
`label`, `probe` or `comparison` in terms of `U`, and no compatibility
of `fixedFieldUnionProbeCover` with maps of families or with scalar
extension. `UnionProbePiece` has no field for the field map of
`comparison`, and the module states no lemma about it. No function test
is stated: `Cover.eventually_isNearIdentity` of
`SemilinearAffinoidProbeCover`, which takes a cover with a finite index
type, applies to the cover constructed here. The union is taken in the fibre over one field `K`; unions of
spaces over different fields are not treated.

## Source

The analytic disjoint union is the one used in V. G. Berkovich, *Étale
equivariant sheaves on p-adic analytic spaces* (unfinished manuscript,
1996), Construction 1.1.2, p. 2 (PDF p. 2), where the induced space is
the disjoint union of copies of a space indexed by the cosets of an
open subgroup. That manuscript assumes from §1.1, p. 1, onwards that
all analytic spaces are Hausdorff; this module does not use that
hypothesis and allows an arbitrary family in place of the coset copies.
The manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).

The finiteness of the cover comes from compactness of an affinoid
chart range together with the quasinet property of the atlas, by the
argument of V. G. Berkovich, *Étale cohomology for non-Archimedean
analytic spaces*, Publ. Math. IHÉS 78 (1993), Lemma 1.1.2(ii), printed
p. 14 (PDF p. 11): a member of a net of compact sets contained in a
finite union of members is a finite union of members each contained in
one of them.

Neither passage states that an affinoid domain of a disjoint union is
covered by finitely many affinoid domains of the components, or the
comparison squares recorded in `UnionProbePiece`; they are derived
from the normalization of probes, the transport of chart covers along
localized isomorphisms and the description of the charts of a
saturated disjoint union in the Library.
