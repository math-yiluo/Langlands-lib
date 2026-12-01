# Completed scalar extension on equivariant analytic test objects

Let \(F\) be a finite extension of \(\mathbf Q_p\), complete and
ultrametric as a normed \(\mathbf Q_p\)-algebra, and let
\(C=\widehat{\overline F}\) be the completion of an algebraic closure.
The absolute Galois group `Field.absoluteGaloisGroup F` carries its Krull
topology.

## Hausdorff test objects over a fixed field

For a complete ultrametric field \(K\), `fixedFieldHausdorffProperty K` is
the property of a compatible analytic presentation over \(K\) that its
underlying topological space is Hausdorff. For a morphism property \(P\) of
saturated presentations and a Hausdorff object \(X\),
`FixedFieldHausdorffSite P X` is the category of arrows \(U\to X\) between
Hausdorff objects whose image under the saturation functor
`localizedSaturationFunctor` has \(P\), with all commuting triangles over
\(X\) as morphisms. Here \(P\) is the étale or the quasi-étale property of
the Library.

## The continuity statement

`CompletedGaloisAffinoidContinuityStatement p F` says: for every Hausdorff
compatible analytic space \(X\) over \(F\), the action
`completedGaloisAnalyticAction p F X` of the absolute Galois group on the
scalar extension of \(X\) to \(C\) satisfies `IsContinuousSemilinearAction`,
the compact affinoid tests at the identity. This action sends \(\sigma\) to
the Cartesian lift over \(\sigma_C^{-1}\), where \(\sigma_C\) is the
completed coefficient automorphism of \(C\) extending \(\sigma\); its field
component is the inverse \(\sigma_C^{-1}\) (`fieldMap_coefficientLift`), which
makes the lifts a left action. The theorem
`completedGaloisAffinoidContinuity` proves it by restricting
`isContinuousSemilinearAction_completedGaloisAnalyticAction` of the helper
module `CompletedGaloisAffinoidContinuity`, which needs no Hausdorff
hypothesis.

## The lifted functors

`completedGaloisSemilinearExtension` restricts
`completedGaloisEquivariantScalarExtension p F` to Hausdorff objects and
lifts it into `SemilinearGSpace (Field.absoluteGaloisGroup F)`. The scalar
extension is Hausdorff by `t2Space_localizedExtend`. After
`completedGaloisEquivariantScalarExtension_ρAut` identifies its action with
`completedGaloisAnalyticAction`, the affinoid tests hold by
`completedGaloisAffinoidContinuity`.

`completedGaloisEtaleExtension hE X` and
`completedGaloisQuasiEtaleExtension hE X` go from
`FixedFieldHausdorffSite` for the étale (resp. quasi-étale) property over
\(X\) to `SemilinearEquivariantEtaleSite` (resp.
`SemilinearEquivariantQuasiEtaleSite`) over the lifted extension of \(X\).
Each is built in three steps:

1. forget the arrow property, keeping the arrow \(U\to X\) of Hausdorff
   objects;
2. apply `completedGaloisSemilinearExtension` to the arrow and to each
   triangle over \(X\) (`Over.post`);
3. check that the image arrow, after forgetting the action, has the
   varying-field property.

The image arrow, after forgetting its action, is the extended arrow over
\(C\) with identity field map. For step 3, `localizedExtend_etale_quasiEtale`
moves the étale and quasi-étale properties across the comparison of scalar
extension with atlas saturation, and `varyingFieldEtale_fixedFieldMap`
(resp. `varyingFieldQuasiEtale_fixedFieldMap`) turns an arrow with identity
field map into a varying-field arrow. Triangles impose no further condition.

Both functors take the hypothesis
`hE : GroundFieldExtensionEtaleStatement.{u, u, max u v}`: extending a
complete ultrametric ground field preserves the étale and quasi-étale
properties of morphisms of saturated presentations. This module does not
prove it. The Library proves it as `groundFieldExtensionEtale` in
`Langlands.Geometry.Analytic.GroundFieldExtensionEtaleProof`, and a user of
these functors may supply that theorem.

## Sources and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF pp. 1–2, assumes all
analytic spaces Hausdorff. It calls an action of a topological group
continuous when the map to the automorphism group is continuous for the
topology given by finite families of compact analytic domains and analytic
functions on them. Example 1.1.1(i), p. 2, states that the Galois action on
\(X\widehat\otimes\widehat{k^a}\) is continuous for a \(k\)-analytic
\(X\). The Lean takes \(k=F\) finite over \(\mathbf Q_p\) and checks the
affinoid tests of `IsContinuousSemilinearAction` for the probes of the
Library, not continuity for all compact analytic domains. Section 1.2,
p. 3, gives the site functor of a morphism \(X'(G')\to X(G)\), here of
\(\widehat X(\mathrm{Gal})\to X\). Example 1.2.1(ii), pp. 3–4, states the
equivalence of topoi for this morphism, which is a separate assertion and
not made here, as is any comparison of coverings. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

Berkovich, *Étale cohomology for non-Archimedean analytic spaces*, Publ.
Math. IHÉS 78 (1993), §1.4, printed p. 30 (PDF p. 27), defines analytic
extension of the ground field. Its Corollary 3.3.8, printed p. 63 (PDF
p. 60), says ground field extension preserves étale morphisms, the étale
half of `GroundFieldExtensionEtaleStatement`. Literature ID
`berkovich-1993-etale-cohomology`, SHA-256
`06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.

Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994),
Lemma 3.1(i), printed p. 544 (PDF p. 6), gives the quasi-étale half: ground
field extension preserves quasi-étale morphisms. Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
