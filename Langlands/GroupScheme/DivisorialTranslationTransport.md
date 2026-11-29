# A divisorial image of rational group translation

## Setting

Let `k` be a field, with no further hypothesis, and `S = Spec k`. Let
`G` be a group scheme over `S` with smooth structure morphism and
connected underlying space.

A term `d : SmoothFieldCartierBoundaryCompactification G.X.hom`
(module `Langlands.AlgebraicGeometry.SmoothFieldCartierBoundary`) is a
compactification `c = d.val` of the structure morphism of `G`: a scheme
`c.Z` with a proper morphism `c.g : c.Z ⟶ S` and an open immersion
`c.i : G ⟶ c.Z` over `S`, together with the following properties. The
scheme `c.Z` is integral, the image of `c.i` is dense, every local ring
of `c.Z` is integrally closed, and there is an invertible ideal sheaf on
`c.Z` whose support is the complement of the image of `c.i`. So `c.Z` is
a proper normal integral model containing `G` as a dense open, and the
boundary is the support of an effective Cartier divisor.

`compactificationChart G c` is the chart of `G` on the model
`Y = Over.mk c.g`: the chart scheme is `G` itself, mapped to `G` by the
identity and to `c.Z` by `c.i`.

## `DivisorialTranslationData`

Let `Y` be an integral scheme over `S` and `A : GroupTranslationChart G
Y`. A term of the structure `DivisorialTranslationData G A` consists of:

- `target`: a scheme over `S` that is proper over `k`, integral and
  separated, with every local ring integrally closed (`normal`);
- `chart`: a `GroupTranslationChart G target`, a nonempty common open of
  `G` and the new model;
- `point`: a point of `A.domainOver chart`, the maximal domain of the
  translation `G ×ₖ Y ⇢ target` from the product with the *original*
  model `Y` to the new model, defined by the two charts as in
  `Langlands.GroupScheme.GroupTranslationChart`;
- `source_dvr`: the local ring of `G ×ₖ Y` at the image of `point` under
  `A.domainInclusion chart` is a discrete valuation ring;
- `source_over_nongeneric`: the projection of that image to `Y` is not
  the generic point of `Y`;
- `image_height_one`: the local ring of `target` at the value
  `A.actionHom chart` of the translation at `point` has Krull dimension
  one.

The structure records only these fields. It does not record that the
point lies over the boundary of a compactification or that the new model
is a modification of the old one.

## `DivisorialTranslationTransportStatement`

`DivisorialTranslationTransportStatement` is the following proposition
for the field `k`. Let `G` be a group scheme over `S` with smooth
structure morphism and connected underlying space, and let
`d : SmoothFieldCartierBoundaryCompactification G.X.hom`. If the
structure morphism of `G` is not proper, then
`DivisorialTranslationData G (compactificationChart G d.val)` is
nonempty.

So for a nonproper smooth connected group and any proper normal integral
compactification with Cartier boundary, there are a proper normal
integral model with a group chart and a point of codimension one of
`G ×ₖ c.Z`, lying over a nongeneric point of `c.Z`, at which the
translation to the new model is defined with value a point of
codimension one.

The theorem `exists_divisorialTranslationData` proves
`DivisorialTranslationTransportStatement` for every field `k`.

## Proof of `exists_divisorialTranslationData`

*The boundary point.* Let `t` be the maximal translation `G ×ₖ c.Z ⇢
c.Z` extending left multiplication on `G`
(`maximalCompactificationTranslation`). It is dominant. Since `G` is not
proper, the boundary is nonempty, and
`exists_divisorialBoundaryTranslation` of
`Langlands.GroupScheme.DivisorialGroupTranslation` gives a point `x` of
the domain of `t` whose local ring is a discrete valuation ring, whose
value `t(x)` lies in the boundary, and whose residue field is large: the
transcendence degree over `k` of the function field of `G ×ₖ c.Z` is at
most one more than that of the residue field at `x`.
Translation preserves the boundary
(`compactificationTranslation_preserves_boundary`), so the projection of
`x` to `c.Z` also lies in the boundary. The generic point of `c.Z` lies
in `G`. Hence neither `t(x)` nor the projection of `x` is generic.

*The modification.* Restrict the valuation of the local ring at `x`
along `t` to the function field of `c.Z`
(`restrictedStalkValuation`, in
`Langlands.AlgebraicGeometry.DivisorialValuationRestriction`). Its
center on `c.Z` is `t(x)`, which is not generic. By
`restrictedValuationResidueTrdeg_le_one_drop`, the transcendence degree
over `k` of the function field of `c.Z` is at most one more than that of
the residue field of the restricted valuation.
`properDivisorialModel` of
`Langlands.AlgebraicGeometry.ProperDivisorialModel` then gives a proper
birational morphism `m.modification : m.Z ⟶ c.Z` from a normal integral
scheme on which the center of the restricted valuation has a local ring
of Krull dimension one. The new model is `Z = m.Z` over `S`. By
`exists_partialMap_to_divisorialModel` of
`Langlands.AlgebraicGeometry.DivisorialModelLift`, the map `t` lifts
near `x` to a morphism `b` to `m.Z` whose value at `x` is that center.

*The charts.* `m.commonOpen` is a dense open of `c.Z`, and
`m.openEmbedding` is a dominant open immersion of the whole of
`m.commonOpen` into `m.Z` whose composite with the modification is the
inclusion of `m.commonOpen` in `c.Z`. The private lemma `model_range`
shows that the image of `m.openEmbedding` is the full inverse image of
`m.commonOpen` under the modification: `m.openEmbedding` factors through
that inverse image as a section of the restricted modification, which is
separated, so the section is a closed immersion; its image is closed and
dense, hence everything. The chart of `G` on the new model is a
different, smaller open immersion. The inverse image of `m.commonOpen`
under `c.i` is a nonempty open of `G`, and the private chart
`modelChart` maps it to `m.Z` by the restriction of `m.openEmbedding` to
the intersection of `m.commonOpen` with the image of `c.i`. So the image
of the chart is contained in the image of `m.openEmbedding`, and it is
smaller whenever `m.commonOpen` is not contained in the image of `c.i`.

*Comparison of lifts.* Assume `c.Z` and `m.Z` separated. The private
lemma `rationalLift_eq` states that two partial maps from an integral
scheme to `m.Z` define the same rational map when their composites with
the modification define the same rational map to `c.Z` and one of these
composites is dominant. Its proof uses `model_range`
for the whole of `m.commonOpen` and does not involve the chart of `G`.
On the intersection of the two domains the composites with the
modification agree, and the inverse image of `m.commonOpen` under this
common composite is a dense open, by dominance. There both maps land in
the inverse image of `m.commonOpen` under the modification, so both
factor through `m.openEmbedding`. The two factorizations agree, since
they agree after composition with the inclusion of `m.commonOpen` in
`c.Z`. So the two maps agree on a dense open, and then on the
intersection of their domains because `m.Z` is separated.

*Comparison.* The translation `G ×ₖ c.Z ⇢ m.Z` defined by the two charts
and the local lift `b` both compose with the modification to the
translation `t`. By `rationalLift_eq` they are the same rational map.
Maximality (`exists_lift_maximal_domain_of_open` of
`Langlands.AlgebraicGeometry.RationalMapOpenRepresentative`) shows that
the domain of `b` lies in the maximal domain of the chart translation
and that the two maps agree there. So `x` gives a point of
`A.domainOver B` whose image in `G ×ₖ c.Z` is `x` and whose value is the
height-one center. The three fields follow: the local ring of
`G ×ₖ c.Z` at `x` is the local ring of the open domain of `t` at `x`, a
discrete valuation ring; the projection of `x` is not generic; and the
value has a local ring of Krull dimension one.

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4,
Lemma 4.4, pp. 7–8, and its use in the proof of Proposition 4.1, p. 8.
Lemma 4.4: for a dominant regular map `α : X → Y` of irreducible
varieties with `Y` complete and a prime divisor `D` of `X` not
dominating `Y`, there is a birational regular map `β : Y' → Y` from a
complete variety such that `β⁻¹ α (D)` is a divisor. Milne applies it to
the rational translation `G × X̄ ⇢ X̄` on a normal compactification with
boundary of pure codimension one and a component of `G × E`.

The proposition here is derived from that step over an arbitrary field,
for the scheme-theoretic compactification data above. It records the
output as a point of the maximal domain of the translation into the new
model, in place of replacing the compactification.
