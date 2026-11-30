# Covering probes from contained saturated charts

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K`. No Hausdorff or compactness assumption is made
on the space of `A`. Write `Q` for the localization functor on
compatible presentations, `R` for the localized saturation functor,
which is fully faithful, and `S` for the saturation
`saturationFunctor.obj A` of `A`. The ambient object is
`X = withField K (Q.obj A)` in `SpaceOverField`; its underlying space
is the space of `A`, which is also the space of `S`.

For an index `i` of the atlas of `S`, `S.chartDomain i` is the analytic
domain of `S` whose carrier is the range of the chart `i`, and
`saturatedChartProbe A i`, defined in
`SemilinearAffinoidProbeNormalization`, is the affinoid probe of `X`
whose presentation is that domain with the charts of `S` contained in
it and whose greatest chart is `i`. The underlying space of the source
of this probe is the carrier of `S.chartDomain i` with the subspace
topology. `Cover` is the structure of `SemilinearAffinoidProbeCover`: a
family of probes of `X` with arrows of `SpaceOverField` into the source
of a given probe that commute with the arrows to `X` and are jointly
surjective on points.

## Declarations

`saturatedChartProbeComparison A i` is an isomorphism, in the
localization of saturated presentations, from `R` applied to the
localized presentation of `saturatedChartProbe A i` to the localized
analytic domain `S.domain (S.chartDomain i)`. It is the image under the
localization functor of saturated presentations of the saturation
comparison isomorphism (`saturationIso`) of that domain.

`saturatedChartProbeComparison_hom_comp` proves that the comparison
followed by the localized inclusion of the domain `S.chartDomain i`
into `S` is `R.map` of the inclusion of `saturatedChartProbe A i`. It
is the defining equation of the probe inclusion read from right to
left.

`underlyingMap_saturatedChartProbe_apply` proves that `underlyingMap`
of the arrow of `saturatedChartProbe A i` sends a point `x` of the
carrier of `S.chartDomain i` to `x.val`, the same point of the space of
`A`. The proof computes the underlying map from
`saturatedChartStrongInclusion`.

The next three declarations take two indices `i` and `j` of the atlas
of `S` and a proof `h` that the range of the chart `j` is contained in
the range of the chart `i`. The last declaration, `saturatedChartCover`,
takes an indexed family of such indices instead; its arguments are
listed in its own entry.

`saturatedChartSubprobeMap A h` is an arrow of `SpaceOverField` from
the source of `saturatedChartProbe A j` to the source of
`saturatedChartProbe A i`, with identity field map. The localized
inclusion of `S.chartDomain j` into `S` has its points in the carrier
of `S.chartDomain i` by `h`, so it factors through the localized domain
of `S.chartDomain i` (`SaturatedAtlasPresentation.domainLift`).
Conjugating the factor by the two comparison isomorphisms gives a map
between the images under `R` of the two probe sources; its preimage
under the fully faithful functor `R`, viewed in `SpaceOverField`
through `fixedFieldAnalyticInclusion K`, is the arrow.

`saturatedChartSubprobeMap_comp` proves that
`saturatedChartSubprobeMap A h` followed by the arrow of
`saturatedChartProbe A i` is the arrow of `saturatedChartProbe A j`.
The proof applies the faithful functor `R` and uses
`saturatedChartProbeComparison_hom_comp` for both indices and the
defining equation of the factorization.

`underlyingMap_saturatedChartSubprobeMap_apply` proves that
`underlyingMap (saturatedChartSubprobeMap A h)` sends a point `x` of
the carrier of `S.chartDomain j` to a point of the carrier of
`S.chartDomain i` with the same value in the space of `A`. It follows
from `saturatedChartSubprobeMap_comp` and
`underlyingMap_saturatedChartProbe_apply`.

`saturatedChartCover` takes an index `i`, an index type `I` in an
arbitrary universe `z`, a family `j : I → S.presentation.atlas.Index`,
a proof `hs` that the range of each chart `j k` is contained in the
range of the chart `i`, and a proof `hc` that the range of the chart
`i` is contained in the union of the ranges of the charts `j k`. It
gives the `Cover (saturatedChartProbe A i) I` with members
`saturatedChartProbe A (j k)` and inclusions
`saturatedChartSubprobeMap A (hs k)`. The commutation with the arrows
to `X` is `saturatedChartSubprobeMap_comp`, and joint surjectivity on
points follows from `hc` and
`underlyingMap_saturatedChartSubprobeMap_apply`. The type `I` is not
assumed finite or nonempty; when `I` is empty, `hc` forces the range of
the chart `i` to be empty.

## Scope

The module does not prove that a given chart of `S` has a finite family
of charts satisfying `hs` and `hc` with prescribed properties, and it
does not prove that `saturatedChartSubprobeMap A h` is an affinoid
domain embedding. It treats probes of the form `saturatedChartProbe A
i` only; `exists_iso_saturatedChartProbe` of
`SemilinearAffinoidProbeNormalization` compares an arbitrary probe of
`X` with one of these. It does not state any function test: for a
finite `I`, `Cover.eventually_isNearIdentity` of
`SemilinearAffinoidProbeCover` applies to the cover constructed here.

## Source

The atlas of `S` formalizes the enlarged atlas of V. G. Berkovich,
*Étale cohomology for non-Archimedean analytic spaces*, Publ. Math.
IHÉS 78 (1993), Proposition 1.2.6, printed pp. 17–18 (PDF pp. 14–15):
the family of all affinoid domains of members of the net is a net, and
the atlas extends to it uniquely up to canonical isomorphism.

The probes `saturatedChartProbe A i` are the affinoid-domain inputs of
the function tests of V. G. Berkovich, *Vanishing cycles for formal
schemes*, Invent. Math. 115 (1994), §6, printed pp. 557–558 (PDF
pp. 19–20). That section assumes throughout that all analytic spaces
are Hausdorff (its opening sentence, printed p. 557); it defines the
tests on compact analytic domains and remarks, before Proposition 6.1
on printed p. 558, that the tests given by an affinoid domain, an
analytic function on it and a positive bound suffice. The construction
of this module does not use the Hausdorff hypothesis and holds for
every compatible presentation `A`, as stated in Setting.

Neither source states the factorization of one chart domain through
another as a map of presentations or the covering family built here;
they are derived from the factorization of maps through analytic
domains and the full faithfulness of the localized saturation functor
in the Library.
