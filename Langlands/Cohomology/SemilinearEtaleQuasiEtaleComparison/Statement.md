# Semilinear étale and quasi-étale cohomological change of site

## Setting

`G` is a group with a topology, and `X : SemilinearGSpace G` is a Hausdorff
object of `SpaceOverField` with an action of `G` by automorphisms, which
may act on the ground field, satisfying the affinoid tests of
`IsContinuousSemilinearAction` at the identity. The coefficients are module
sheaves over a commutative ring `R` in the universe
`max (u + 1) (v + 1) z w`, which contains the sites and the acting group.
Berkovich works with abelian sheaves, the case `R = ULift ℤ` in this
coefficient universe. Both cohomology statements take `IsTopologicalGroup G`.
The cohomology functors and `smoothEtaleToCompactProbe` use the group
structure and topology on `G`.

The equivariant sites are `semilinearEquivariantEtaleTopology X` and
`semilinearEquivariantQuasiEtaleTopology X`. In the étale case a family
covers when its underlying family is jointly surjective on points. In the
quasi-étale case its underlying arrows must generate a covering sieve of
the compact Hausdorff probe topology `varyingFieldQuasiEtaleTopology`.
\(\mu_G^*\) is `semilinearEquivariantEtaleToCompactProbeInverseImage X R`,
which takes the underlying presheaf, left Kan extends along the opposite
of `SemilinearEquivariantEtaleSite.toQuasiEtaleSite X`, and sheafifies.

## Invariant cohomology

`equivariantEtaleCohomology X R q` is the `q`-th right derived functor of
sections at the identity test object \(X\to X\) of the equivariant étale
site, giving \(H^q_{\text{ét}}(X(G),F)\) in this model.
`equivariantQuasiEtaleCohomology X R q` is the same at the image of the
identity test in the equivariant quasi-étale site. Both sites are
essentially small in the coefficient universe, which gives sheafification
and enough injectives.

`EquivariantSemilinearEtaleQuasiEtaleCohomologyStatement X R` assumes
`[IsTopologicalGroup G]` and the size premise `OpenQuotientsSmall.{max u v, z}`
(every coset set \(G/N\) for \(N\) open is small in the atlas universe). It
asserts that for every \(q\) there exists a natural isomorphism
\[
H^q_{\text{ét}}(X(G),F)\;\cong\;H^q_{\text{qét}}(X(G),\mu_G^*F)
\]
of functors on module sheaves of the equivariant étale site. The statement
asks only for some natural isomorphism, not that it be the canonical map
induced by \(\mu_G\).

## Smooth cohomology

`smoothEtaleToCompactProbe X R` sends a smooth étale sheaf
(`SemilinearEtaleGSheaf`) to its change of site
`semilinearEtaleToCompactProbeInverseImage` on the twisted quasi-étale site,
as an object of `SemilinearQuasiEtaleGSheaf`. By the definition of étale
smoothness, for every compact Hausdorff quasi-étale test, every admissible
lift on an open subgroup and every section of this inverse image, an open
subgroup of the acting subgroup fixes that section.

The second statement takes the following hypotheses.

- `[IsTopologicalGroup G]`;
- an instance of `Langlands.Sheaf.Equivariant.LocalActionSystem.HasFiniteEquivariantRefinements`
  for `semilinearCompactLiftSystem X.obj.ρAut` and the twisted
  quasi-étale topology `varyingFieldTwistedQuasiEtaleTopology X.obj.ρAut`;
- `hμ : VaryingFieldEtaleToCompactProbeContinuityStatement X.obj.V`,
  continuity of the ordinary inclusion of étale into quasi-étale tests;
- `h : SemilinearEtaleToCompactProbeLeftExactStatement X.obj.ρAut R`, left
  exactness of the change of site;
- an instance `EnoughInjectives (SemilinearEtaleGSheaf X.obj.ρAut R)`.

The abelian structure and exact inclusion use the refinement instance,
`hμ` and `h`. Given `hμ`, image pullbacks for the étale forgetful functor,
`OpenQuotientsSmall` and `SemilinearEtaleGSheafToposComparisonStatement`,
`semilinearEtaleGSheaf_enoughInjectives` supplies the enough-injectives
instance.

`SmoothSemilinearEtaleQuasiEtaleCohomologyStatement` assumes
`OpenQuotientsSmall.{max u v, z}`. It asserts that for every \(q\) there exists
a natural isomorphism of functors to smooth representations
\[
H^q_{\text{ét}}(X\{G\},F)\;\cong\;H^q_{\text{qét}}(X\{G\},\mu^*F).
\]
The left side is `smoothCohomology` of the module
`SemilinearEtaleGlobalComparison`. The right side is `smoothCohomology` of
`SemilinearQuasiEtaleGlobalComparison` applied after
`smoothEtaleToCompactProbe`. Again only the existence of a natural
isomorphism is asserted.

## Sources and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, Theorem 1.6.1(iii), printed and PDF p. 13. For
every étale abelian sheaf on \(X(G)\) it gives canonical isomorphisms
\(H^q_{\text{ét}}(X(G),F)\cong H^q_{\text{qét}}(X(G),\mu^*F)\) and
\(H^q_{\text{ét}}(X\{G\},F)\cong H^q_{\text{qét}}(X\{G\},\mu^*F)\). The proof,
p. 14, reduces to vanishing of \(R^q\mu_{G*}\mu_G^*F\) for \(q\ge1\), using
the ordinary comparison of Berkovich 1994, Theorem 3.3(ii).
Section 1.2, p. 3, gives the morphisms of sites \(\mu\) and \(\mu_G\).
Definition 1.4.1, pp. 7–8, gives smoothness. Corollary 1.4.3, p. 10, gives
\(F\cong\mu_*\mu^*F\) for the equivariant change of site. There `X` is a
Hausdorff space with a continuous action of a topological group (§1.1,
pp. 1–2). The statements here are for module sheaves, assert natural
isomorphisms without naming them, and take the hypotheses listed above.
The displayed groups are those of the model. Interpreting the smooth
cohomology as the groups of Theorem 1.6.1(iii) requires identifying the
smooth sites with the source's \(G\)-sheaf categories, as used in Theorem
1.4.2.

The smooth statement differs in three further respects of scope. The
equivariant sites have Hausdorff objects, as in the source, but the
twisted étale and quasi-étale categories have all ordinary test arrows
over \(X\) as objects, with no Hausdorff condition. Hausdorffness enters
only through the compact Hausdorff probes and the compact Hausdorff test
objects that carry admissible lifts. The continuity of the action and of
each lift is `IsContinuousSemilinearAction`, the Library's affinoid-test
formulation of the continuity of §1.1, which the source defines through the
topology given by compact analytic domains and analytic functions on them.
Smoothness is tested for every admissible lift, not only for the canonical
action of an open subgroup in Definition 1.4.1. Identifying the two tests
needs the canonical action to be a lift on an open subgroup and any two
lifts to agree after open restriction. `SemilinearCompactQuasiEtaleActionLiftStatement`
formulates existence and agreement for admissible lifts.
`SemilinearActionLift.isDiscreteSection_of_agreeOn` transfers discreteness
between agreeing lifts.

Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994),
§3, printed p. 544 (PDF p. 6), gives the ordinary quasi-étale covering
rule. Each point has a neighbourhood that is a finite union of images of
affinoid domains of the covering objects. The quasi-étale topologies here
use the compact Hausdorff probe test. For each arrow from a compact
Hausdorff test object, the pulled-back sieve must contain a finite jointly
surjective family with compact Hausdorff sources.

Theorem 3.3(ii), printed p. 545 (PDF p. 7), compares ordinary étale
cohomology on a quasi-étale test object with quasi-étale cohomology after
the ordinary inverse image. This is the comparison used for the higher
direct-image vanishing in the proof of Equish Theorem 1.6.1(iii).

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
varying-field test. The cohomology propositions use the actual equivariant
and twisted inverse images for the compact-probe topologies.

Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
