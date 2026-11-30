# Domain tests on compatible sections and the affinoid function tests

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

`G` is a group in an arbitrary universe `z` with a topology, and
`ρ : G →* Aut X` is a homomorphism. `IsContinuousSemilinearAction ρ`,
defined in `SemilinearAnalyticContinuity`, says that for every affinoid
probe `U` of `X`, every element `b` of the algebra of its greatest
chart and every `ε > 0`, the function test `U.IsNearIdentity (ρ g) b ε`
holds for all `g` in a neighbourhood of `1`. The topology of `G` is
assumed to be a group topology only in the two declarations for which
this is stated.

For an `S.AnalyticDomain` `D`, the module `SemilinearCompactDomainAction`
defines the compatible presentation `semilinearDomainAtlas A D`, whose
space is `D.carrier` with the subspace topology, and the arrow
`semilinearDomainArrow A D` of `SpaceOverField`, with identity field
map, from the domain object
`X_D = withField K (Q.obj (semilinearDomainAtlas A D))` to `X`.

For an object `Y` of `SpaceOverField`, `AffinoidTestSections Y` is the
ring of compatible families of elements of the greatest-chart algebras
of all affinoid tests of `Y`, defined in `AffinoidTestSections`; an
arrow `f : Y ⟶ Z` induces the ring homomorphism
`pullback f : AffinoidTestSections Z →+* AffinoidTestSections Y`. For a
compatible presentation `B` over `K` and a section `s` on
`withField K (Q.obj B)`, `absoluteValue B s x` is the real number
defined in `AffinoidTestSectionValues`, the absolute value of `s` at
the point `x` of the space of `B`.

## Declarations

`eventually_absoluteValue_pullback_sub A ρ hρ hA s ε hε` assumes
`IsContinuousSemilinearAction ρ` (`hρ`), that the whole space of `A` is
compact (`hA`), a section `s` in `AffinoidTestSections X` and `ε > 0`.
The topology of `G` need not be a group topology. It proves that for
all `g` in a neighbourhood of `1` and every point `x` of the space of
`A`,

`absoluteValue A (pullback (ρ g).asIso.hom s - s) x ≤ ε`.

The proof covers the space by finitely many chart ranges of the
saturated atlas, which is possible because the chart ranges form a
quasinet. For each of these charts `i`, the function test of the
element `eval (saturatedChartTest A i) s` on the probe
`saturatedChartProbe A i` holds near `1`, and finitely many
neighbourhoods are intersected. A passing test gives, by
`boundedPullback_of_isNearIdentity`, an automorphism of the source of
the probe covering `ρ g` and a bound on the Banach spectrum of the
chart algebra for the difference of the bounded pullback of that
element and the element. The compatibility of `s` (`eval_comp`)
identifies this bounded pullback with the value of
`pullback (ρ g).asIso.hom s` on the chart, so the bound is the bound
for the value of `pullback (ρ g).asIso.hom s - s` on the chart, and
`absoluteValue_le_of_chartCover` gives the bound at every point.

`IsNearIdentityOnDomain A D σ s ε` is a proposition for an analytic
domain `D` of `S`, not assumed compact, an automorphism `σ` of `X`, a
section `s` in `AffinoidTestSections X_D` and a real number `ε`. It
says that there is an automorphism `a` of `X_D` with

`a.asIso.hom ≫ semilinearDomainArrow A D = semilinearDomainArrow A D ≫ σ.asIso.hom`

such that for every point `x` of `D.carrier`,

`absoluteValue (semilinearDomainAtlas A D) (pullback a.asIso.hom s - s) x ≤ ε`.

`eventually_isNearIdentityOnDomain A ρ hρ D hD s ε hε` assumes that `G`
is a topological group, `IsContinuousSemilinearAction ρ`, that
`D.carrier` is compact, a section `s` in `AffinoidTestSections X_D` and
`ε > 0`. It proves that `IsNearIdentityOnDomain A D (ρ g) s ε` holds
for all `g` in a neighbourhood of `1`. The proof applies the preceding
theorem to the presentation `semilinearDomainAtlas A D`, whose space is
compact, and to the homomorphism `compactDomainAction A D ρ hρ hD` from
the open subgroup `compactDomainOpenStabilizer A ρ hρ D hD` to
`Aut X_D`, which satisfies `IsContinuousSemilinearAction` by
`isContinuousSemilinearAction_compactDomainAction`. The automorphism
`a` is the value of that homomorphism and its square is
`compactDomainAction_comm`. The image in `G` of a neighbourhood of `1`
in the open subgroup is a neighbourhood of `1` in `G`.

`isContinuousSemilinearAction_of_chartDomainTests A ρ h` does not
assume a group topology. The hypothesis `h` says that for every index
`i` of the atlas of `S`, every element `b` of the algebra of the chart
`i` and every `ε > 0`, the proposition

`IsNearIdentityOnDomain A (S.chartDomain i) (ρ g) (ofTopAlgebra (saturatedChartProbe A i).topPresentation b) ε`

holds for all `g` in a neighbourhood of `1`; here `S.chartDomain i` is
the analytic domain of `S` given by the range of the chart `i`, the
domain object of that domain is the source of the probe
`saturatedChartProbe A i`, and `ofTopAlgebra` sends `b` to the section
given by its bounded pullbacks. The theorem proves
`IsContinuousSemilinearAction ρ`. In the proof, the arrow of
`saturatedChartProbe A i` equals `semilinearDomainArrow A (S.chartDomain i)`.
Both arrows are images under `fixedFieldAnalyticInclusion K` of
fixed-field inclusions, and these two fixed-field inclusions have the
same image under the localized saturation functor
`CompatibleAtlasPresentation.localizedSaturationFunctor`. Faithfulness
of that functor gives equality of the fixed-field inclusions, and applying
`fixedFieldAnalyticInclusion K` gives equality of the domain and probe
arrows in `SpaceOverField`. By `pullback_ofTopAlgebra` and
`absoluteValue_ofTopAlgebra`, the domain bound at the chart value of a
spectrum point `x` is the bound `x (U.boundedPullback a.asIso.hom b - b) ≤ ε`
for `U = saturatedChartProbe A i`, and
`isNearIdentity_of_boundedPullback` gives the function test of `b` on
that probe. An arbitrary probe of `X` is isomorphic over `X` to some
`saturatedChartProbe A i` by `exists_iso_saturatedChartProbe`, and
`isNearIdentity_of_intertwiningIso` transports the test of the pulled
back element along that isomorphism.

`isContinuousSemilinearAction_iff_compactSectionTests A ρ` assumes that
`G` is a topological group. It proves that
`IsContinuousSemilinearAction ρ` holds if and only if for every
analytic domain `D` of `S` with `D.carrier` compact, every section `s`
in `AffinoidTestSections X_D` and every `ε > 0`, the proposition
`IsNearIdentityOnDomain A D (ρ g) s ε` holds for all `g` in a
neighbourhood of `1`. The forward direction is
`eventually_isNearIdentityOnDomain`. The converse applies the preceding
theorem to the chart domains, which are compact
(`isCompactDomain_chartDomain`).

## Scope

The tests are stated for one domain and one section at a time. The
module does not define the subgroups given by finite families of
compact domains, sections and bounds, and it does not prove that such
subgroups form a basis of neighbourhoods of `1` in `G`; the topology of
`G` is given. The domains are analytic domains of the saturation of the
given presentation `A`; the module does not transport the tests to a
domain presented by another atlas. The functions tested on a domain are
elements of `AffinoidTestSections X_D`; the module does not compare
this ring with sections of a structural sheaf over the domain. The
forward implication of the equivalence is proved only for a
topological group, since it uses the open stabilizer.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.1, pp. 1–2, assumes that all analytic
spaces are Hausdorff and defines the topology of the automorphism group
`𝒢(X)` by the subgroups of automorphisms `σ` with `σ(U_i) = U_i` and
`ρ(σ_i^* f_ij − f_ij) ≤ t_ij` for a finite family of compact analytic
domains `U_i`, analytic functions `f_ij` on them and positive numbers
`t_ij`; an action of a topological group `G` is continuous if
`G → 𝒢(X)` is continuous. V. G. Berkovich, *Vanishing cycles for formal
schemes*, Invent. Math. 115 (1994), §6, printed pp. 557–558 (PDF
pp. 19–20), under the same Hausdorff hypothesis, sets
`ρ(f) = max |f(x)|`, gives the same definition and remarks before
Proposition 6.1 on p. 558 that every element of `E(X)` is bounded below
by an infimum of elements defined by triples of an affinoid domain, a
function on it and a positive number.

`IsNearIdentityOnDomain` is the condition of these definitions for one
compact domain `U_i`, one function and one bound, with two differences:
the function is a compatible affinoid test section on the domain
object, and the bound is required at every point in place of a bound
on the maximum. The Library states its continuity condition with
affinoid probes only. The cited passages do not state the equivalence
proved here; the remark before Proposition 6.1 concerns the affinoid
triples but gives no argument. The equivalence is derived from the
finite covering of a compact analytic domain by charts of the saturated
atlas, the action of the open stabilizer on a compact domain, the
normalization of probes and the point values of test sections in the
Library. The Hausdorff hypothesis of the sources is not used. The
manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
