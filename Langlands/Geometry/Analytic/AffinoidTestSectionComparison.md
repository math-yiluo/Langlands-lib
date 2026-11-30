# Evaluation of chart sections on affinoid tests

## Setting

`SpaceOverField.{u, v}` is the category of analytic spaces over varying
complete ultrametric fields in universe `u`. For an indexed affinoid
atlas `a`, `a.ChartSections` (module `AtlasChartSections`) is the
algebra of families `(s_i)` of elements of the algebras of all charts
`i` of `a` with `a.restriction i j h s_j = s_i` whenever the range of
the chart `i` lies in the range of the chart `j`, and
`IndexedAffinoidAtlas.ChartSections.eval i` is the `i`-th component.
For an object `X` of `SpaceOverField`, `ChartSections X` is the value
at `X` of the presheaf of rings `chartSectionPresheaf` of
`GroundFieldChangingChartSections`, and an arrow `f : X ⟶ Y` induces
the ring homomorphism `ChartSections.pullback f` from `ChartSections Y`
to `ChartSections X`. For a compatible presentation `A` over a field
`K` and `X = withField K (Q.obj A)`, with `Q` the localization functor,
`ChartSections X` is the ring `A.presentation.atlas.ChartSections`.

`AffinoidTestSections X` (module `AffinoidTestSections`) is the ring of
families assigning to every `AffinoidTest P` of `X` an element of the
algebra `P.presentation.topAlgebra` of the greatest chart of `P`,
compatibly with the field-changing bounded pullbacks along all arrows
of tests over `X`. A test `P` has a ground field, a greatest-chart
presentation over it and an arrow `P.map` to `X`; its ground field
need not be that of `X`.

No Hausdorff or compactness assumption is made.

## Declarations

`TopChartPresentation.eval_chartSections_pullback P T f s` takes
complete ultrametric fields `K`, `L`, greatest-chart presentations
`P` over `L` and `T` over `K` of type
`TopChartPresentation.{u, max u v, max u v}`, an arrow
`f : P.overField ⟶ T.overField` of `SpaceOverField` and a chart section
`s` of the atlas of `T`. It proves that the component of
`ChartSections.pullback f s` at the greatest chart of `P` equals
`P.fieldChangingPullback T f` applied to the component of `s` at the
greatest chart of `T`. The proof writes `f` through its representative
`P.fieldChangingRepresentative T f`, a morphism of compatible
presentations over `L` into the scalar extension of `T` along the field
map of `f`. By `pullback_homMk_localizationFunctor_map` the pullback
of chart sections along `f` is the scalar extension of chart sections
followed by the chart section pullback of the representative;
`eval_extendChartSections` and `eval_chartSectionPullback` compute the
two steps on greatest charts, and the result is the definition of
`fieldChangingPullback`.

`evalChartSection P`, for an affinoid test `P` of `X`, is the ring
homomorphism `ChartSections X →+* P.presentation.topAlgebra` that pulls
a chart section back along `P.map` and takes the component at the
greatest chart of `P`.

`ofChartSections : ChartSections X →+* AffinoidTestSections X` sends a
chart section `s` to the family `P ↦ evalChartSection P s`. The
compatibility along an arrow of tests follows from the preceding
theorem and `ChartSections.pullback_comp`. `eval_ofChartSections`
records `eval P (ofChartSections s) = evalChartSection P s`.

`pullback_ofChartSections f s`, for an arrow `f : X ⟶ Y` of
`SpaceOverField` and a chart section `s` of `Y`, proves

`pullback f (ofChartSections s) = ofChartSections (ChartSections.pullback f s)`,

by `ChartSections.pullback_comp`.

`ofChartSections_ofGreatestChart P b` takes a presentation `P` of type
`TopChartPresentation.{u, max u v, max u v} K` and an element `b` of
the algebra of its greatest chart. It proves that `ofChartSections`,
for `X = P.overField`, sends the chart section
`ofGreatestChart P.topChart P.top_contains b`, the family of
restrictions of `b`, to the test section `ofTopAlgebra P b`, the family
of field-changing pullbacks of `b`. Both sides have the value `b` on
the test given by the identity of `P.overField`, and a test section on
`P.overField` is determined by that value (`topAlgebraEquiv`).

The remaining declarations take a complete ultrametric field `K`, an
object `A` of `K.CompatibleCategory.{u, v}`, the ambient object
`X = withField K (Q.obj A)` and the atlas `a'` of the saturation
`saturationFunctor.obj A`, which has a chart for every affinoid domain
of a chart of `A`. `saturatedChartTest A i` is the test of `X` given by
the chart `i` of `a'` (module `AffinoidTestSectionValues`), and
`saturationEquiv` is the algebra equivalence between chart sections of
`a'` and chart sections of the atlas of `A` (module
`AtlasChartSectionSaturation`).

`eval_saturatedChartTest_ofChartSections A i s`, for an index `i` of
`a'` and a chart section `s` of the atlas of `A`, proves that
`eval (saturatedChartTest A i) (ofChartSections s)` equals the
component at `i` of `saturationEquiv.symm s`. The map of the test is
the image of the morphism of compatible presentations
`saturatedChartStrongInclusion A i`, so by `pullback_fixedField_map`
the pullback of chart sections along it is the chart section pullback
of that morphism. Its pullback from the chosen chart of `A` containing
the domain to the greatest chart is the structural homomorphism of the
affinoid domain (`saturatedChartStrongInclusion_pullback_parent`),
which is the formula `eval_saturationEquiv_symm` for the inverse of
the saturation equivalence.

`toChartSections A` is the ring homomorphism
`AffinoidTestSections X →+* A.presentation.atlas.ChartSections` that
sends a test section `s` to the family
`i ↦ eval (saturatedChartTest A i) s` on `a'`, which is a chart section
of `a'` by `eval_saturatedChartTest_restriction` of
`AffinoidTestSectionChartRestrictions`, and then applies
`restrictSaturation` to obtain a chart section of the atlas of `A`.

`toChartSections_ofChartSections A s` proves, for every chart section
`s` of the atlas of `A`,

`toChartSections A (ofChartSections s) = s`.

By the preceding theorem the saturated family of `ofChartSections s` is
`saturationEquiv.symm s`, and `saturationEquiv` is `restrictSaturation`
as a map.

## Scope

The module proves that `toChartSections A` is a left inverse of
`ofChartSections` on `X = withField K (Q.obj A)`. It does not prove the
other composite, `ofChartSections (toChartSections A s) = s`, and so
does not prove that either map is bijective; it contains no separate
injectivity statement. It does not compare `ChartSections X` or
`AffinoidTestSections X` with sections of a structural sheaf. The maps
are ring homomorphisms; no norm or topology on either ring is
considered.

## Source

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), §1.2, Definition 1.2.3, printed
p. 16 (PDF p. 13), defines an affinoid atlas with its bounded
homomorphisms `α_{V/U}` for nested members of the net; a chart section
is a family compatible with these homomorphisms. Proposition 1.2.6 and
its proof, printed pp. 17–18 (PDF pp. 14–15), enlarge the atlas by the
affinoid domains contained in a member of the net; this is the
saturated atlas. In §1.3, printed p. 25 (PDF p. 22), the structural
sheaf is obtained from morphisms to the affine line, with
`Hom(X, A¹) = 𝒜` for an affinoid space `X = ℳ(𝒜)`. The ground field
extension functor is in §1.4, printed p. 30 (PDF p. 27).

The cited passages define neither chart sections as compatible families
on the whole net nor sections as compatible families on affinoid tests,
and state none of the comparisons proved here. These are derived from
the functoriality of chart sections on `SpaceOverField`, the
computation of field-changing pullbacks on greatest charts and the
saturation equivalence in the Library. The registered source is
`berkovich-1993-etale-cohomology` (SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`).
