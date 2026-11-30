# Domain tests on chart sections and the compact continuity criterion

## Setting

`K` is a complete ultrametric field in universe `u`, and `A` is an
object of `K.CompatibleCategory.{u, v}`, a compatible affinoid atlas
presentation over `K`. No Hausdorff assumption is made on the space of
`A`, and compactness is assumed only where this is stated. Write `Q`
for the localization functor on compatible presentations and `S` for
the saturation `saturationFunctor.obj A`. The ambient object is
`X = withField K (Q.obj A)` in `SpaceOverField`, the category of
analytic spaces over varying fields; its underlying space is the space
of `A`, which is also the space of `S`.

For an object `Y` of `SpaceOverField`, `ChartSections Y` is the value at
`Y` of the presheaf of rings `chartSectionPresheaf` of
`GroundFieldChangingChartSections`, and an arrow `f : Y ⟶ Z` induces the
ring homomorphism `ChartSections.pullback f`. For `Y = X` this ring is
`A.presentation.atlas.ChartSections`, the families of elements of the
algebras of all charts of the atlas of `A` compatible with the
restrictions between nested charts. The ring homomorphism
`AffinoidTestSections.ofChartSections` of `AffinoidTestSectionComparison`
sends a chart section to the compatible family of its values on all
affinoid tests, and `AffinoidTestSections.absoluteValue` of
`AffinoidTestSectionValues` is the absolute value of such a family at a
point of the space.

For an `S.AnalyticDomain` `D`, the module `SemilinearCompactDomainAction`
defines the compatible presentation `semilinearDomainAtlas A D`, whose
space is `D.carrier` with the subspace topology, and the arrow
`semilinearDomainArrow A D` of `SpaceOverField`, with identity field
map, from the domain object
`X_D = withField K (Q.obj (semilinearDomainAtlas A D))` to `X`.

In the two equivalences, `G` is a group in an arbitrary universe `z`
with a topology making it a topological group, and `ρ : G →* Aut X` is
a homomorphism. `IsContinuousSemilinearAction ρ`, defined in
`SemilinearAnalyticContinuity`, says that for every affinoid probe `U`
of `X`, every element `b` of the algebra of its greatest chart and every
`ε > 0`, the function test `U.IsNearIdentity (ρ g) b ε` holds for all
`g` in a neighbourhood of `1`.

## Declarations

`ChartSections.absoluteValue A s x`, for `s : ChartSections X` and a
point `x` of the space of `A`, is the real number
`AffinoidTestSections.absoluteValue A (ofChartSections s) x`.

`ChartSections.absoluteValue_chart A s i x` takes a chart section `s` of
the atlas of `A`, an index `i` of the atlas of `S` and a point `x` of
the Banach spectrum of the algebra of the chart `i`. It proves that the
absolute value of `s` at the chart image of `x` equals `x` evaluated on
the component at `i` of the chart section of the saturated atlas that
corresponds to `s` under the inverse of
`IndexedAffinoidAtlas.ChartSections.saturationEquiv`. The proof combines
`AffinoidTestSections.absoluteValue_chart` with
`AffinoidTestSections.eval_saturatedChartTest_ofChartSections`.

`ChartSections.continuous_absoluteValue A s` proves that
`ChartSections.absoluteValue A s` is continuous on the space of `A`; it
is `AffinoidTestSections.continuous_absoluteValue` for
`ofChartSections s`.

`IsNearIdentityOnChartSections A D σ s ε` takes an analytic domain `D`
of `S`, not assumed compact, an automorphism `σ` of `X`, a chart section
`s : ChartSections X_D` and a real number `ε`. It says that there is an
automorphism `a` of `X_D` with

`a.asIso.hom ≫ semilinearDomainArrow A D = semilinearDomainArrow A D ≫ σ.asIso.hom`

such that for every point `x` of `D.carrier`,

`ChartSections.absoluteValue (semilinearDomainAtlas A D) (ChartSections.pullback a.asIso.hom s - s) x ≤ ε`.

A private lemma
proves that this proposition is equivalent to
`IsNearIdentityOnDomain A D σ (ofChartSections s) ε` of
`SemilinearCompactSectionTests`, by unfolding both definitions and using
that the ring homomorphism `ofChartSections` preserves differences and
commutes with pullback (`pullback_ofChartSections`).

`isContinuousSemilinearAction_iff_compactChartSectionTests A ρ` assumes
that `G` is a topological group. It proves that
`IsContinuousSemilinearAction ρ` holds if and only if for every
analytic domain `D` of `S` with `D.carrier` compact, every
`s : ChartSections X_D` and every `ε > 0`, the proposition
`IsNearIdentityOnChartSections A D (ρ g) s ε` holds for all `g` in a
neighbourhood of `1`. The forward implication applies
`eventually_isNearIdentityOnDomain` to the section `ofChartSections s`
and the private lemma. For the converse,
`isContinuousSemilinearAction_of_chartDomainTests` reduces the claim to
the chart domains `S.chartDomain i` and the sections
`ofTopAlgebra P b`, where `P` is the greatest-chart presentation of
`saturatedChartProbe A i`, whose space is the domain object of
`S.chartDomain i`, and `b` is an element of its greatest-chart algebra.
The chart section `ofGreatestChart P.topChart P.top_contains b` has
`ofChartSections` equal to `ofTopAlgebra P b` by
`ofChartSections_ofGreatestChart`, and the chart domain is compact by
the first component of `S.isCompactDomain_chartDomain i`; the
hypothesis for this domain and this chart section then gives the test.

`isContinuousSemilinearAction_iff_compactStructuralSectionTests A ρ` is
the same equivalence with `s` ranging over the sections on `D` of
`S.structuralSectionSheaf`, the sheaf of `K`-algebras on the quasinet
topology of the analytic domains of `S` defined in
`AnalyticDomainStructuralSections`. The value of that sheaf on `D` is
by definition the chart section ring of the domain object of `D`, so the
proof is the preceding theorem.

## Scope

The tests are stated for one domain and one chart section at a time.
The module does not define the subgroups given by finite families of
compact domains, sections and bounds, and it does not prove that such
subgroups form a basis of neighbourhoods of `1` in `G`; the topology of
`G` is given. The domains are analytic domains of the saturation of the
given presentation `A`. The absolute value of a chart section is
defined through its affinoid test section; the module computes it only
at chart images of spectrum points. The identification of the
structural section sheaf on `D` with the chart section ring of `X_D` is
definitional; the module does not compare these sections with
morphisms to the affine line. Both equivalences are proved only for a
topological group.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
unfinished manuscript (1995–1996), §1.1, pp. 1–2 (PDF pp. 1–2), assumes
all analytic spaces Hausdorff, considers finite families of compact
analytic domains `U_i`, functions `f_ij` on them and positive numbers
`t_ij`, defines the subgroup of automorphisms `σ` with `σ(U_i) = U_i`
and `ρ(σ_i^* f_ij − f_ij) ≤ t_ij`, and calls an action continuous when
the homomorphism to the automorphism group is continuous for the
resulting topology. V. G. Berkovich, *Vanishing cycles for formal
schemes*, Invent. Math. 115 (1994), §6, printed pp. 557–558 (PDF
pp. 19–20), works with Hausdorff analytic spaces, writes
`ρ(f) = max |f(x)|`, gives the same definitions and remarks before
Proposition 6.1 that each family has a smaller one defined by affinoid
domains, functions on them and positive numbers. The domain test here
is one member of such a family, with a chart section as function; the
module does not assume the Hausdorff property.

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic
spaces*, Publ. Math. IHÉS 78 (1993), Definition 1.2.3, printed p. 16
(PDF p. 13), defines an affinoid atlas with its bounded homomorphisms
`α_{V/U}` for nested members of the net; a chart section is a family
compatible with these homomorphisms. In §1.3, printed p. 25 (PDF p. 22),
the G-topology on an analytic space has as coverings the families of
analytic domains that are quasinets, and the structural sheaf on this
site is obtained from morphisms to the affine line, with
`Hom(X, A¹) = 𝒜` for an affinoid space `X = ℳ(𝒜)`.

The cited passages state neither the domain test on chart sections nor
its equivalence with the affinoid continuity condition. These are
derived from the domain tests on affinoid test sections in
`SemilinearCompactSectionTests` and the comparison of chart sections
with affinoid test sections in `AffinoidTestSectionComparison`.
