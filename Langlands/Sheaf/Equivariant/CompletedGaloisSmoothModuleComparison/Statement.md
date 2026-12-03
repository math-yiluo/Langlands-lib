# Completed Galois descent to smooth semilinear sheaves

## Setting

Let \(F\) be a finite extension of \(\mathbf Q_p\), let
\(C=\widehat{\overline F}\) and let \(G\) be the absolute Galois group
`Field.absoluteGaloisGroup F` with its Krull topology. Let \(X\) be a
compatible analytic space over \(F\) whose underlying space is Hausdorff,
and let \(X_C\) be its scalar extension to \(C\) with the natural semilinear
\(G\)-action (`completedGaloisSemilinearExtension`). The element \(\sigma\)
acts by the Cartesian lift over \(\sigma_C^{-1}\), where \(\sigma_C\) is
the automorphism of \(C\) extending \(\sigma\), so that the lifts form a left
action. Let \(R\) be a commutative ring in the universe
`max (u + 1) (v + 1) w`. Sheaves take values in \(R\)-modules in that
universe. The module takes a proof `hE` of
`SaturatedAtlasPresentation.GroundFieldExtensionEtaleStatement.{u, u, max u v}`
to build the test functors.
`SaturatedAtlasPresentation.groundFieldExtensionEtale` proves that
proposition.

## The statement

`CompletedGaloisSmoothModuleComparisonStatement p F hE X R` is a
conjunction, one part for each topology. In each part a composite of two
functors is built from module sheaves on the fixed-field Hausdorff site over
\(X\). It applies these functors in order.

1. `completedGaloisEtaleEquivariantInverseImage` of the module
   `CompletedGaloisInverseImage` (resp.
   `completedGaloisQuasiEtaleModuleInverseImage` of the module
   `CompletedGaloisModuleComparison.Statement`), the inverse image along
   \(X_C(G)\to X\) to module sheaves on the equivariant site over \(X_C\);
2. `semilinearEtaleSmoothInverseImage` (resp.
   `semilinearQuasiEtaleDiscreteInverseImage`), the inverse image along
   \(b\colon X_C\to X_C(G)\) with values in the smooth sheaves
   `SemilinearEtaleGSheaf` (resp. `SemilinearQuasiEtaleGSheaf`) on the
   twisted site of \(X_C\).

In the étale case the source topology is `fixedFieldHausdorffTopology etale X`,
which equals `fixedFieldHausdorffEtaleTopology X` by
`fixedFieldHausdorffEtaleTopology_eq`; in the quasi-étale case it is
`fixedFieldHausdorffQuasiEtaleTopology X`.

The second functor needs a proof `h` that the inverse image is smooth,
`SemilinearEtaleInverseImageSmooth` (resp.
`SemilinearQuasiEtaleInverseImageDiscrete`). Each part asserts that such an
`h` exists and that the composite for it is an equivalence of categories.
Smoothness is tested on compact Hausdorff quasi-étale test objects for every
admissible semilinear lift. In the étale case it is tested after the change
of site to the quasi-étale topology.

## The derivation

`completedGaloisSmoothModuleComparison_of_comparisons` derives the statement
from the following hypotheses.

1. `hXe : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X_C)`;
2. `hXq : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldQuasiEtale X_C)`;
3. `hcomp : SaturatedAtlasPresentation.QuasiEtaleCompStatement` for the
   field \(C\) of \(X_C\);
4. `hmodule : CompletedGaloisModuleToposComparisonStatement p F hE X R`;
5. `het : SemilinearEtaleGSheafToposComparisonStatement X_C R hXe`;
6. `hqe : SemilinearQuasiEtaleGSheafToposComparisonStatement X_C R hXq`.

The size premise `OpenQuotientsSmall.{max u v, u}` is proved in the
derivation, since \(G\) lies in `Type u`. In the étale case,
`semilinearEtaleGSheafToposComparison_of_comp` applies `het` with the
continuity of the ordinary change of site supplied from `hE` and `hcomp`. In
the quasi-étale case `hqe` applies directly. Each gives a smoothness witness
and invertible unit and counit of the adjunction with invariant sections. So
the second functor is an equivalence. The first functor is an equivalence by
`hmodule`, and the composite of the two equivalences is the asserted one.

## Sources and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript. Example 1.2.1(ii), printed and PDF pp. 3–4, states
that for a \(k\)-analytic \(X\) and \(G=\operatorname{Gal}(k^s/k)\) the
inverse image for \(\overline X(G)\to X\) is an isomorphism of topoi.
Definition 1.4.1, pp. 7–8, and Theorem 1.4.2, pp. 8–10, identify the topos
of \(\overline X(G)\) with \(G\)-sheaves on \(\overline X\). The composite
of the two equivalences is a derived consequence. The statement here takes
\(k=F\) finite over \(\mathbf Q_p\) and the
Hausdorff spaces of the source's standing assumption (§1.1, p. 1). It uses
sheaves of \(R\)-modules in place of sheaves of sets.

The smooth sheaves differ from the source's in three further respects of
scope. The fixed-field and equivariant sites have Hausdorff objects, but the
twisted étale and quasi-étale categories of \(X_C\) have all ordinary test
arrows as objects, with no Hausdorff condition; Hausdorffness enters only
through the compact Hausdorff probes and the compact Hausdorff test objects
that carry admissible lifts. The continuity of the action and of each lift
is `IsContinuousSemilinearAction`, the Library's affinoid-test formulation
of the continuity of §1.1, which the source defines through the topology
given by compact analytic domains and analytic functions on them. Smoothness
is tested for every admissible lift, not only for the canonical action of an
open subgroup in Definition 1.4.1. Identifying the two tests needs the
canonical action to be a lift on an open subgroup and any two lifts to agree
after open restriction. `SemilinearCompactQuasiEtaleActionLiftStatement`
formulates existence and agreement for admissible lifts.
`SemilinearActionLift.isDiscreteSection_of_agreeOn` transfers discreteness
between agreeing lifts.

Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994),
§3, printed p. 544 (PDF p. 6), gives the ordinary quasi-étale covering rule.
Each point has a neighbourhood that is a finite union of images of affinoid
domains of the covering objects. The quasi-étale topologies here use the
compact Hausdorff probe test. For each arrow from a compact Hausdorff test
object in the ordinary site, the pulled-back sieve must contain a finite
jointly surjective family with compact Hausdorff sources.

The Library relates the two rules through normalization and saturation of
the ordinary sites. On a Hausdorff object of the saturated fixed-field site,
`SaturatedAtlasPresentation.compactProbeQuasiEtaleHausdorffComparison`
identifies the compact-probe test with the condition that every point has a
neighbourhood that is a finite union of chart images along arrows of the
sieve. `fixedFieldSaturationQuasiEtale_isDenseSubsite` and
`fixedFieldQuasiEtaleInclusion_isDenseSubsite` (the latter given
`GroundFieldExtensionEtaleStatement`, proved as
`SaturatedAtlasPresentation.groundFieldExtensionEtale`) are equivalences
that preserve and reflect covering sieves and keep underlying spaces, so the
comparison applies to the fixed-field representative of a Hausdorff
varying-field test. The corollary
`completedGaloisSmoothModuleComparison_of_comparisons` supplies continuity
in the étale case through `semilinearEtaleGSheafToposComparison_of_comp`.
That theorem calls `varyingFieldEtaleToCompactProbeContinuity_of_comp`,
which uses `fixedFieldSaturationQuasiEtale_isDenseSubsite` and
`fixedFieldQuasiEtaleInclusion_isDenseSubsite`, together with their étale
counterparts `fixedFieldSaturationEtale_isDenseSubsite` and
`fixedFieldEtaleInclusion_isDenseSubsite`, to move continuity of the
ordinary change of site from the saturated fixed-field sites to the
varying-field sites. The Hausdorff chart comparison
`SaturatedAtlasPresentation.compactProbeQuasiEtaleHausdorffComparison`
explains how the compact-probe test relates to Berkovich's covering rule.

Lemma 3.1(i) of Berkovich 1994, p. 544, gives stability of quasi-étale
morphisms under composition, the content of `QuasiEtaleCompStatement`.
Literature ID `berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
