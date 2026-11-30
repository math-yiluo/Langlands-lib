# Affinoid probes presented by saturated charts

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K` whose space and index types lie in universe
`max u v`. No Hausdorff or compactness assumption is made on the space
of `A`. Write `Q` for the localization functor on compatible
presentations, `R` for the localized saturation functor, which is fully
faithful, and `S` for the saturation of `A`, the saturated presentation
`saturationFunctor.obj A`. An index `i` of the atlas of `S` is a
member of the family of local affinoid domains of the atlas of `A`.
The Library chooses for it a representative
`A.presentation.atlas.saturatedRepresentative i`, which consists of an
index `j` of the atlas of `A`, called the parent chart below, and a
full affinoid domain `D` of the algebra of that chart; the algebra of
the chart `i` of `S` is the algebra of `D`, and `D.baseMap` is the
bounded structural map from the algebra of the parent chart to it.

The ambient object is `X = withField K (Q.obj A)` in `SpaceOverField`.
A `SemilinearAffinoidProbe X`, defined in
`SemilinearAnalyticContinuity`, is a compatible presentation `atlas`
over `K` with a chart whose range contains the range of every chart
and a map `inclusion : Q.obj atlas ⟶ Q.obj A` whose image under `R` is
an affinoid domain embedding; `arrow` is the inclusion as an arrow of
`SpaceOverField` with identity field map, and `algebra` is the algebra
of the greatest chart.

## Declarations

`saturatedChartAtlas A i` is the compatible presentation of the
analytic domain of `S` given by the chart `i`: its space is the range
of that chart with the subspace topology, and its charts are the charts
of `S` whose ranges lie in that range.

`saturatedChartProbe A i` is the probe of `X` with presentation
`saturatedChartAtlas A i` and greatest chart the chart `i` itself
(`chartTopIndex`). Its inclusion is the unique map `f` of localized
presentations for which `R.map f` is the localized inclusion of the
chart domain into `S`, precomposed with the image under the
localization functor of saturated presentations of the saturation
comparison isomorphism (`saturationIso`) of the chart domain; `f` exists and is unique because `R` is fully faithful.

`saturatedChartProbe_algebra` proves, by definitional unfolding, that
the algebra of `saturatedChartProbe A i` is the algebra of the chart
`i` of `S`.

`localizedSaturationFunctor_map_saturatedChartProbe_inclusion` is the
defining equation of the inclusion: `R.map` of it equals the composite
described above.

`saturatedChartStrongInclusion A i` is a morphism of compatible
presentations from the presentation of `saturatedChartProbe A i` to
`A`, before localization. It is the restriction to the original atlases
(`originalRestriction`) of the composite of the saturation comparison
isomorphism of the chart domain with the inclusion of the chart domain
into `S`.

`localizationFunctor_map_saturatedChartStrongInclusion` proves that
`Q.map (saturatedChartStrongInclusion A i)` is the inclusion of
`saturatedChartProbe A i`.

`saturatedChartStrongInclusion_parent_admissible` proves that the base
map of `saturatedChartStrongInclusion A i` sends the range of the
greatest chart of the probe into the range of the parent chart `j` of
`A`.

`saturatedChartStrongInclusion_pullback_parent` proves that the bounded
pullback of `saturatedChartStrongInclusion A i` from the parent chart
`j` of `A` to the greatest chart of the probe is `D.baseMap`. The proof
writes the pullback of the composite as the composite of two pullbacks.
The pullback of the saturation comparison at an original chart is the
bounded identity up to the proved equality of algebras
(`directFromSaturation_pullback_original_heq`). The pullback of the
domain inclusion from the saturated index of the parent chart is the
restriction of the atlas of `S` from that index to `i`; since the
representative of an original chart is the whole chart
(`saturatedRepresentative_original`), that restriction is `D.baseMap`.

`range_underlyingMap_saturatedChartProbe` proves that the range of
`underlyingMap` of the arrow of `saturatedChartProbe A i`, a subset of
the underlying space of `X`, which is the space of `A`, is the range of the map sending a point `x` of the
Banach spectrum of the probe algebra to the image under the parent
chart `j` of the point of the spectrum of the parent algebra induced
from `x` by `D.baseMap`. The proof uses that every point of the probe
lies in the range of its greatest chart and that the strong inclusion
commutes with the charts through its pullback.

`exists_iso_saturatedChartProbe` proves that for every probe `U` of
`X` there are an index `i` of the atlas of `S` and an isomorphism
`b : Q.obj U.atlas ≅ Q.obj (saturatedChartProbe A i).atlas` of
localized presentations such that the image of `b.hom` in
`SpaceOverField`, composed with the arrow of `saturatedChartProbe A i`,
is `U.arrow`. The index and the isomorphism come from the affinoid
domain embedding condition on `U.inclusion`, which gives a chart of `S`
and an isomorphism of `R.obj (Q.obj U.atlas)` with the localized chart
domain; full faithfulness of `R` gives `b` and the equation. The
theorem asserts existence only: the index `i` is not determined by `U`
in the statement, and no compatibility of `b` with the chosen greatest
charts is asserted.

## Scope

The charts of the saturation are indexed by `localDomainFamily`, the subsets
represented as full affinoid domains of a single chart of the original
atlas. An affinoid domain of the ambient space that lies in no single
original chart is therefore not a chart of this saturation. For the
two-point space `M(k × k)` presented by its two point charts, the whole
space is an affinoid domain of itself and is not a saturated chart. A
`SemilinearAffinoidProbe` carries the predicate `isAffinoidDomain`, which
is `IsAffinoidDomainEmbedding` for the saturated image of its inclusion.
This predicate supplies a chart of the saturation and an isomorphism of
the saturated source with that chart domain over the canonical inclusion.
`exists_iso_saturatedChartProbe` composes this isomorphism with the inverse
of the source comparison and transports it to the compatible localization
by full faithfulness of the saturation functor. Faithfulness gives the
equality of the two inclusions. The equality is between analytic maps over
the ambient space, so it retains their action on the bounded algebras.
Thus the comparison applies to the probes of the Lean structure, whose own
data place each of them in one original chart, and makes no assertion about
other affinoid domains.

The module treats probes of an object of the form `withField K
(Q.obj A)`; it does not transport the statements to an arbitrary object
of `SpaceOverField` isomorphic to such an object. The isomorphism of
`exists_iso_saturatedChartProbe` is one of localized presentations; the
module does not lift it to an isomorphism of compatible presentations
and does not compare function tests on the two probes
(`SemilinearAffinoidProbeNaturality` contains `liftProbeIso` and
`isNearIdentity_of_iso` for that). It does not prove that a compact
analytic domain is covered by finitely many probes.

## Source

The saturated atlas is the enlargement of Berkovich, *Étale cohomology for
non-Archimedean analytic spaces*, Publ. Math. IHÉS 78 (1993), §1.2,
Proposition 1.2.6, printed pp. 17–18. There the family of all affinoid
domains of members of a given net is a net, and the atlas extends to it
uniquely up to canonical isomorphism. The proof assigns to each new member
the algebra it has in a fixed member of the net containing it and
constructs the bounded restriction homomorphisms. The stored original
parent of a saturated chart and the point image formula above are the data
of that enlargement. Proposition 1.2.13, printed p. 21, is a different
step. It constructs the maximal atlas on the collection defined immediately
before it on that page: the special subsets `W` whose glued algebra `A_W` is
affinoid, whose canonical map `W → M(A_W)` is a homeomorphism, and for which
the members of some special covering of `W` are affinoid domains under that
identification. This module does not use it, and such subsets need not be
charts of the saturation. Literature ID `berkovich-1993-etale-cohomology`,
SHA-256 `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.

The compact analytic domains and functions on them that define the
topology of the automorphism group are those of V. G. Berkovich,
*Étale equivariant sheaves on p-adic analytic spaces* (unfinished
manuscript, 1996), §1.1, pp. 1–2. Berkovich works with analytic
domains and does not discuss presentations by atlases; the statement
that every affinoid probe is isomorphic over the ambient space to the
probe of a chart of the saturated atlas, and the description of that
probe through the parent chart, are derived from the saturation
constructions of the Library and are not statements of the manuscript.
The manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
