# Chart restrictions of compatible affinoid test sections

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K`. No Hausdorff or compactness assumption is made
on the space of `A`; two theorems assume that one finite union of chart
ranges is Hausdorff, as stated below. Write `Q` for the localization
functor on compatible presentations and `S` for the saturation
`saturationFunctor.obj A`, whose atlas `a` has a chart for every
affinoid domain of a chart of `A`. The ambient object is
`X = withField K (Q.obj A)` in `SpaceOverField`.

For indices `i`, `j` of `a` with the range of the chart `i` contained
in the range of the chart `j`, the atlas carries the bounded
`K`-algebra homomorphism `a.restriction i j h` from the algebra of `j`
to the algebra of `i`.

`AffinoidTestSections X` is the ring of compatible families of
elements of the greatest-chart algebras of all affinoid tests of `X`
(module `AffinoidTestSections`), and `saturatedChartTest A i` is the
test given by the chart `i` of `S` (module
`AffinoidTestSectionValues`); the algebra of its greatest chart is the
algebra of `i`.

A `FiniteChartGluingData` `d` of the atlas `a` (module
`FiniteChartGluingAlgebra`) consists of a natural number `d.size`,
indices `d.index k` for `k : Fin d.size`, and for every pair `k`, `l`
an index `d.overlap k l` whose chart range is the intersection of the
ranges of the charts `d.index k` and `d.index l`. Its locus `d.locus`
is the union of the ranges of the charts `d.index k`.
`d.SectionAlgebra` is the algebra of tuples `(b_k)` of elements of the
algebras of the charts `d.index k` such that for all `k`, `l` the
restrictions of `b_k` and `b_l` to the chart `d.overlap k l` are
equal, and `d.projection k` is the `k`-th coordinate. When `d.locus`
is a Hausdorff subspace, `d.originalRestriction k hk`, for an index
`k` of `a` whose chart range lies in `d.locus`, is the bounded
homomorphism from `d.SectionAlgebra` to the algebra of `k` constructed
by descent in `FiniteChartSubordinateCover`, and `d.restrictionTo e h`,
for a second gluing datum `e` with `e.locus ⊆ d.locus`, is the bounded
homomorphism `d.SectionAlgebra → e.SectionAlgebra` of
`FiniteChartHausdorffComparison`.

## Declarations

`TopChartPresentation.fieldChangingPullback_fixedField_map P T f` takes
two greatest-chart presentations `P`, `T` over `K`, of type
`TopChartPresentation.{u, max u v, max u v} K`, and a morphism
`f : P.compatibleObject ⟶ T.compatibleObject` of compatible
presentations over `K`. The image of `f` under `Q` and the inclusion
`fixedFieldAnalyticInclusion K` is an arrow of `SpaceOverField` with
identity field map. The theorem proves that the bounded ring
homomorphism `P.fieldChangingPullback T` of that arrow, defined in
`FieldChangingTopChartPullbacks` through the scalar extension of `T`
along the field map, equals the bounded ring homomorphism underlying
the pullback of the strong morphism `f` between the greatest charts,
`f.toStrongHom.pullbackAtTop T.topChart T.top_contains P.topChart`.
In the proof, the representative of the arrow into the scalar
extension of `T` along the identity of `K`, composed with the
comparison of that scalar extension with `T`
(`compatibleExtendId`), is `f`, because both have the same
localization and a morphism to a presentation with a greatest chart is
determined by its localization (`greatestTargetHomEquiv`). The
pullback of the comparison on the greatest chart is the canonical map
of the algebra into its scalar extension
(`unitCompatibleMap_pullback_same`), and pullbacks of strong morphisms
compose.

`eval_saturatedChartTest_restriction A h s`, for indices `i`, `j` of
`a` with `h : range (a.chart i) ⊆ range (a.chart j)` and a section `s`
in `AffinoidTestSections X`, proves

`a.restriction i j h (eval (saturatedChartTest A j) s) = eval (saturatedChartTest A i) s`.

The compatibility of `s` along the arrow of tests
`saturatedChartSubprobeMap A h` of `SemilinearSaturatedProbeCover`
gives this equation with the field-changing pullback of that arrow in
place of the restriction. That arrow is the image under `Q` and the
fixed-field inclusion of the morphism of compatible presentations
underlying the inclusion of the chart domain of `i` in the chart
domain of `j`; this is proved by cancelling the monomorphism of the
probe of `j` and using the naturality of the saturation comparison.
The preceding theorem then identifies the field-changing pullback with
the pullback of that morphism on greatest charts, which is
`a.restriction i j h`.

`finiteChartSections A d`, for a `FiniteChartGluingData` `d` of `a`, is
the ring homomorphism `AffinoidTestSections X →+* d.SectionAlgebra`
sending `s` to the tuple of the elements
`eval (saturatedChartTest A (d.index k)) s`. The overlap equations hold
by `eval_saturatedChartTest_restriction` applied to the two inclusions
of the chart `d.overlap k l`. No Hausdorff assumption is used.
`projection_finiteChartSections` records the `k`-th coordinate.

`originalRestriction_finiteChartSections A d k hk s` assumes that
`d.locus` is Hausdorff (`T2Space d.locus`), an index `k` of `a` with
the range of its chart contained in `d.locus`, and a section `s`. It
proves

`d.originalRestriction k hk (finiteChartSections A d s) = eval (saturatedChartTest A k) s`.

The proof takes the finite cover of the chart `k` by charts each
contained in the chart `k` and in one of the charts `d.index l`
(`subordinateCoverOfHausdorff`). Two elements of the algebra of `k`
with equal restrictions to all members of this cover are equal
(`algebra_ext_of_restrict_eq`). On each member both sides restrict to
the value of `s` there, by `original_comp_originalRestriction` and
`eval_saturatedChartTest_restriction`.

`restrictionTo_finiteChartSections A d e hde s` assumes that `d.locus`
is Hausdorff and takes a second gluing datum `e` with
`hde : e.locus ⊆ d.locus`. It proves

`d.restrictionTo e hde (finiteChartSections A d s) = finiteChartSections A e s`.

The coordinates of the left side are the maps
`d.originalRestriction (e.index k) _` by `projection_comp_restrictionTo`,
and the preceding theorem applies.

## Scope

The module does not prove that `finiteChartSections A d` is injective
or surjective, and it constructs no map from `d.SectionAlgebra` to
test sections. It states nothing about norms: `finiteChartSections` is
a ring homomorphism, not a bounded one, and `AffinoidTestSections X`
carries no norm in the Library. The first theorem is stated only for
morphisms of compatible presentations over the same field `K` between
presentations with a greatest chart. The comparison of
`AffinoidTestSections X` with sections of a structural sheaf is not
part of this module.

## Source

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), §1.2, Definition 1.2.3, printed
p. 16 (PDF p. 13), defines an affinoid atlas as an assignment of an
affinoid algebra to each member of a net and of a bounded homomorphism
`α_{V/U}` to each pair `U ⊂ V`; these are the restrictions
`a.restriction`. Definition 1.2.7, printed p. 18 (PDF p. 15), defines a
strong morphism as a continuous map with a compatible system of
morphisms of affinoid spaces between members of the nets. On printed
p. 20 (PDF p. 17) a subset `W` is called special if it is compact and
has a finite covering by members `W_i` of the net whose pairwise
intersections are in the net and for which
`𝒜_{W_i} ⊗̂ 𝒜_{W_j} → 𝒜_{W_i ∩ W_j}` is an admissible epimorphism; after
Lemma 1.2.12 the Banach algebra
`𝒜_W = Ker(∏ 𝒜_{W_i} → ∏ 𝒜_{W_i ∩ W_j})` is stated to be independent
of the covering up to a canonical isomorphism (printed pp. 20–21, PDF
pp. 17–18). `d.SectionAlgebra` is this kernel for the family
`d.index`. The ground field extension functor is in §1.4, printed
p. 30 (PDF p. 27).

The Library's `FiniteChartGluingData` does not include the admissible
epimorphism condition of a special covering; the theorems that use
the maps between section algebras assume instead that the finite union
is Hausdorff. The cited passages do not define sections as compatible
families on affinoid tests and state none of the comparisons proved
here; these are derived from the compatibility condition of test
sections, the comparison of the scalar extension along the identity of
`K` with the original presentation, and the descent maps of finite
chart unions in the Library. The registered source is
`berkovich-1993-etale-cohomology` (SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`).
