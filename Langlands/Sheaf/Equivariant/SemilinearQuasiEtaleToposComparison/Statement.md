# Quasi-étale comparison for smooth semilinear actions

Let `G` be a group with a topology and `X : SemilinearGSpace G`: a
Hausdorff object of `SpaceOverField` with an action of `G` by automorphisms,
which may act on the ground field, satisfying the affinoid tests of
`IsContinuousSemilinearAction` at the identity. Let \(R\) be a commutative
ring in the universe `max (u + 1) (v + 1) z uR`. Sheaves take values in
\(R\)-modules in that universe, which contains both sites and the indexing
categories of their Kan extensions.

## Smooth sheaves on the twisted site

The twisted category `TwistedOver varyingFieldQuasiEtale X.obj.ρAut` has as
objects all ordinary quasi-étale test arrows \(U\to X\), the objects of
`VaryingFieldQuasiEtaleSite X.obj`, which is
`varyingFieldQuasiEtale.Over ⊤ X.obj`. The base \(X\) is Hausdorff, but no
Hausdorff condition is imposed on the test object \(U\). A morphism
\(U\to V\) is a group element \(g\) with an arrow \(U\to V\) covering the
action of \(g\) on \(X\). Its topology `varyingFieldTwistedQuasiEtaleTopology`
tests a sieve on its arrows with trivial twist in
`varyingFieldQuasiEtaleTopology`. A sheaf on this site is a quasi-étale
sheaf on \(X\) with an action of \(G\), with the discrete topology,
compatible with the action on \(X\). Hausdorffness enters this site only
in two places: the covering test probes it with compact Hausdorff test
objects, and only compact Hausdorff test objects carry admissible lifts
below. By contrast, the objects of the equivariant site
`SemilinearEquivariantQuasiEtaleSite X` are arrows in `SemilinearGSpace G`,
so their sources are Hausdorff with continuous actions.

`semilinearCompactLiftSystem` is the system of admissible local actions on
the twisted category. On a test object \(U\) with compact Hausdorff
source, a lift is an open subgroup \(H\) of \(G\) with a continuous semilinear
action of \(H\) on \(U\) for which \(U\to X\) is equivariant, restricted to
any smaller open subgroup. Every such lift is admissible, not only a
canonical one. `SemilinearQuasiEtaleGSheaf` is the full subcategory of
sheaves on the twisted site for which every section on such a \(U\) is
fixed by some open subgroup contained in the acting subgroup, for every
admissible lift (`discreteSheafProperty`).

## The functors

`SemilinearQuasiEtaleInverseImageDiscrete X R` says that for every sheaf
\(E\) on the equivariant site `semilinearEquivariantQuasiEtaleTopology X`,
the inverse image `semilinearQuasiEtaleInverseImage X R` of \(E\) lies in
`SemilinearQuasiEtaleGSheaf`. Given a proof `h`,
`semilinearQuasiEtaleDiscreteInverseImage X R h` is the inverse image with
its values in that full subcategory.

`semilinearQuasiEtaleDiscreteInverseImageAdjunction X R hX h` restricts the
adjunction `semilinearQuasiEtaleInverseImageAdjunction` along the full
inclusion of `SemilinearQuasiEtaleGSheaf`. Its right adjoint is the
inclusion followed by `semilinearQuasiEtaleInvariantSheaf`, which takes an
equivariant test object \(V(G)\) to the invariants \(F(V)^G\). Both take the
hypothesis
`hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X)`:
every cospan of equivariant test objects completes to a commutative square
whose image among the ordinary test objects is a pullback square. This
module does not prove it.

## The statement

`SemilinearQuasiEtaleGSheafToposComparisonStatement X R hX` assumes
`[IsTopologicalGroup G]` and states one implication. Suppose
`OpenQuotientsSmall.{max u v, z}` holds: for every open subgroup \(N\) the
coset set \(G/N\) is small in the atlas universe `max u v`. Then there is
a proof `h` of `SemilinearQuasiEtaleInverseImageDiscrete X R`, and the unit
and the counit of the restricted adjunction for `h` are isomorphisms. So
the inverse image is an equivalence from module sheaves on the equivariant
site onto `SemilinearQuasiEtaleGSheaf`. For a topological group, a section
fixed by an open subgroup has an open stabilizer, so the defining property
of `SemilinearQuasiEtaleGSheaf` says the stabilizers are open. The size
hypothesis allows the induced spaces \(U_{G/N}\) of Construction 1.1.2 in
the atlas universe. This module states the comparison and does not prove
it.

## Sources and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript. Section 1.1, printed and PDF pp. 1–2, allows
automorphisms that act on the ground field. It assumes all spaces
Hausdorff and all groups topological groups acting continuously, and gives
Construction 1.1.2 of induced spaces. Section 1.2, p. 3, defines the sites
and the inverse image. Section 1.4, pp. 6–7, uses the Key Lemma to extend
the action of \(G\) to a canonical continuous action of an open subgroup
\(G_U\) on each compact quasi-étale \(U\to X\). Definition 1.4.1, pp. 7–8,
calls a sheaf with an action of \(G_d\) a quasi-étale \(G\)-sheaf if for
every quasi-étale \(U\to X\) with compact \(U\) the action of \(G_U\) on
\(F(U)\) is discrete. Theorem 1.4.2, p. 8, states that the inverse image
for \(b\colon X\to X(G)\) is an equivalence of the quasi-étale topos of
\(X(G)\) with these \(G\)-sheaves. Its proof, steps A.1–A.5, pp. 8–9,
computes the inverse image on compact \(U\) as a colimit over the induced
spaces \(U_{G/N}(G)\) and then proves the two isomorphisms.

The statement here differs from the source as follows. It takes the
hypotheses `hX` and `OpenQuotientsSmall`, and it differs in four further
respects.

1. **Coefficients.** It is for sheaves of \(R\)-modules, where the source
   treats sheaves of sets.
2. **Domains.** In the source every analytic space is Hausdorff (§1.1,
   p. 1), including the test objects of the sites of §1.2. The equivariant
   site here has Hausdorff domains through `SemilinearGSpace`. The ordinary
   site underlying the twisted site admits test objects that are not
   Hausdorff, and compact Hausdorffness restricts only the covering probes
   and the admissible smoothness tests. For a saturated presentation over a
   fixed field, `SaturatedAtlasPresentation.hausdorffQuasiEtaleInclusion_isDenseSubsite`
   shows that the Hausdorff quasi-étale objects, with the finite
   chart-neighbourhood covering families of `hausdorffQuasiEtalePretopology`,
   form a dense subsite of the compact-probe site on all quasi-étale
   objects. With the two equivalences
   of ordinary sites described below, this relates the ordinary site to a
   Hausdorff site like the source's. The Library does not carry this
   passage through the twisted category or to sheaves with an action of
   \(G\), and this module uses none of it. So the comparison of
   `SemilinearQuasiEtaleGSheaf` with the \(G\)-sheaves on the manuscript's
   Hausdorff site is not made here.
3. **Continuity.** Section 1.1 calls an action continuous when the map to
   the automorphism group is continuous, for the topology given by finite
   families of compact analytic domains and analytic functions on them.
   Here `IsContinuousSemilinearAction` is the Library's affinoid-test
   formulation of that notion: a test at the identity on the probes of
   `SemilinearAffinoidProbe` (full domains of single charts) and their
   bounded sections. It is required of the action on \(X\) (through
   `SemilinearGSpace`) and of every lift (`SemilinearActionLift.continuousAction`).
   Its equivalence with the source's topology is not shown.
4. **Lifts.** The source tests the canonical action of \(G_U\) given by
   the Key Lemma. Here every admissible lift on a compact Hausdorff test
   object is tested. The two tests agree once two things hold on each
   compact Hausdorff test object. First, the canonical action, on some open
   subgroup, is itself an admissible lift (continuous for the affinoid
   tests and equivariant). Second, any two lifts agree after restriction to
   an open subgroup. The Library's
   `SemilinearCompactQuasiEtaleActionLiftStatement`, which is stated but
   not proved, asserts that a lift exists and that any two agree in this
   way; it does not mention the canonical action. Given agreement on an
   open subgroup,
   `SemilinearActionLift.isDiscreteSection_of_agreeOn` moves discreteness
   of a section from one lift to the other. This statement neither assumes
   nor proves these geometric facts. They mark a difference of scope, not a
   hypothesis of the comparison.

Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

The quasi-étale coverings are those of `varyingFieldQuasiEtaleTopology`,
the compact Hausdorff probe test of `GroundFieldChangingQuasiEtaleSite`. A
sieve covers when its pullback to every compact Hausdorff test object
contains a finite family from compact Hausdorff objects that is jointly
surjective on points. This test is a construction of the Library. The
covering rule of the source is that of Berkovich, *Vanishing cycles for
formal schemes*, Invent. Math. 115 (1994), §3, printed p. 544 (PDF p. 6):
each point has a neighbourhood that is a finite union of images of affinoid
domains of the covering objects.

The Library relates the two rules through normalization and saturation of
the ordinary sites. On a Hausdorff object of the saturated fixed-field
site, `compactProbeQuasiEtaleHausdorffComparison` identifies the
compact-probe test with the condition that every point has a neighbourhood
that is a finite union of chart images along arrows of the sieve.
`fixedFieldSaturationQuasiEtale_isDenseSubsite` and
`fixedFieldQuasiEtaleInclusion_isDenseSubsite` (the latter given
`GroundFieldExtensionEtaleStatement`, proved as
`SaturatedAtlasPresentation.groundFieldExtensionEtale`) are equivalences
that preserve and reflect covering sieves and keep underlying spaces, so
the comparison applies to the fixed-field representative of a Hausdorff
varying-field test. The Library does not state the composite as one
theorem, and this module uses none of these comparisons.

Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
