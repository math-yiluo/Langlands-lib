# Abelian smooth étale sheaves for semilinear actions

Let `G` be a group, \(\rho\colon G\to\mathrm{Aut}(X)\) an action on an
object of `SpaceOverField` that may act on the ground field, and \(R\) a
commutative ring in the universe `max (u + 1) (v + 1) z w`.
`SemilinearEtaleToCompactProbeLeftExactStatement` uses the group structure
on `G` alone. The other public declarations also take a topology on `G`,
and `semilinearEtaleGSheaf_enoughInjectives` requires `IsTopologicalGroup G`.
Sheaves take values in \(R\)-modules in that universe. Let \(\mu^*\) be
`semilinearEtaleToCompactProbeInverseImage ρ R`, the change of site from
module sheaves on the twisted étale site to module sheaves on the twisted
quasi-étale site with the compact Hausdorff probe topology. It is the
sheafified left Kan extension along the inclusion of twisted étale tests.

## The hypotheses

The abelian structure and the two preservation results take three hypotheses.

- `VaryingFieldEtaleToCompactProbeContinuityStatement X` expresses the
  continuity of the ordinary inclusion of étale into quasi-étale tests.
  It gives `semilinearEtaleToCompactProbeAdjunction` with \(\mu^*\) as
  left adjoint. `varyingFieldEtaleToCompactProbeContinuity_of_comp` proves
  this premise from `GroundFieldExtensionEtaleStatement` and
  `QuasiEtaleCompStatement`. The Library proves the scalar-extension
  statement as `SaturatedAtlasPresentation.groundFieldExtensionEtale`,
  while stability under composition is a separate proposition.
- `SemilinearEtaleToCompactProbeLeftExactStatement ρ R` asserts that
  \(\mu^*\) preserves finite limits. The module states this proposition
  and uses it as a hypothesis in the abelian structure.
- `Langlands.Sheaf.Equivariant.LocalActionSystem.HasFiniteEquivariantRefinements`
  for `semilinearCompactLiftSystem ρ` and `varyingFieldTwistedQuasiEtaleTopology ρ`
  requires each covering sieve of a test with an admissible lift to
  contain a finite covering family of tests with admissible lifts and
  locally equivariant arrows. For a topological group acting on a Hausdorff
  space with `IsContinuousSemilinearAction`,
  `semilinearCompactLiftSystem_hasFiniteEquivariantRefinements` gives this
  instance from the scalar-extension statement and two separate
  propositions, `SemilinearCompactQuasiEtaleActionLiftStatement` and
  `SemilinearCompactQuasiEtaleLiftCompatibilityStatement`.

## The abelian structure

`SemilinearEtaleGSheaf ρ R` is the full subcategory of sheaves \(F\) on the
twisted étale site for which every section of \(\mu^*F\) on a compact
Hausdorff quasi-étale test with an admissible lift is fixed by an open
subgroup of the acting subgroup, for each such lift. This is the inverse
image of the property
`Langlands.Sheaf.Equivariant.LocalActionSystem.discreteSheafProperty`
for `semilinearCompactLiftSystem ρ`. By `LocalActionDiscretePart`, discrete
module sheaves are closed under subobjects, quotients and finite products
and contain zero. The proofs for quotients and finite products use the
refinement instance.

These closure properties pull back along \(\mu^*\). It preserves
monomorphisms, zero and finite products since it preserves finite limits
and epimorphisms since it is a left adjoint. So
`SemilinearEtaleGSheaf ρ R` is closed under subobjects, quotients and finite
products in an abelian category. `semilinearEtaleGSheafAbelian` is
the resulting abelian structure. Kernels and cokernels are computed in the
ambient category of sheaves. So the inclusion
`semilinearEtaleGSheafInclusion` preserves finite limits
(`semilinearEtaleGSheafInclusion_preservesFiniteLimits`) and finite
colimits (`semilinearEtaleGSheafInclusion_preservesFiniteColimits`).

## Enough injectives

For `X : SemilinearGSpace G`, `semilinearEquivariantSite_hasSheafify` and
`semilinearEquivariantSite_enoughInjectives` show that module sheaves on any
equivariant test site `SemilinearGSpace.Over P X` have sheafification and
enough injectives for any Grothendieck topology `J` on that category.
The objects `X` and the equivariant test domains are Hausdorff with
actions satisfying `IsContinuousSemilinearAction`. The site is essentially
small in the coefficient universe, so its module sheaves form a
Grothendieck abelian category.

`semilinearEtaleGSheaf_enoughInjectives` uses `[IsTopologicalGroup G]`
and the following four hypotheses.

1. `hX : HasImagePullbacks (SemilinearGSpace.forgetOver varyingFieldEtale X)`.
   It supplies a commutative square over each equivariant cospan whose
   underlying square is a pullback.
2. `VaryingFieldEtaleToCompactProbeContinuityStatement X.obj.V`.
3. `OpenQuotientsSmall.{max u v, z}` for the left coset sets of the open
   subgroups of `G`.
4. a proof of `SemilinearEtaleGSheafToposComparisonStatement X R hX`.

The comparison gives a smoothness witness and invertible unit and counit of
the restricted adjunction between equivariant étale sheaves and
`SemilinearEtaleGSheaf`. So the two categories are equivalent, and enough
injectives transfer from the equivariant étale site.

## Sources and scope

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript. Section 1.2, printed and PDF p. 3, gives the
morphism of sites \(\mu\). The left-exactness proposition asks for the
finite-limit property of its inverse image in the module-valued model.
Definition 1.4.1, pp. 7–8, defines étale
\(G\)-sheaves by discreteness on compact quasi-étale objects, and
Theorem 1.4.2, pp. 8–10, identifies them with the étale topos of \(X(G)\).
The source treats sheaves of sets and abelian groups. The abelian
structure for module sheaves follows from left exactness of \(\mu^*\),
the change-of-site adjunction and the discrete part construction.
Enough injectives in the full smooth subcategory follow from the
equivalence with module sheaves on the small equivariant site.

The full subcategory also differs from the source's étale \(G\)-sheaves in
three respects of scope. First, the source takes every analytic space
Hausdorff (§1.1, p. 1). Here the space \(X\) of the abelian structure
carries no Hausdorff hypothesis, and the twisted étale and quasi-étale
categories have all ordinary test arrows (`VaryingFieldEtaleSite X` and
`VaryingFieldQuasiEtaleSite X`) as objects. The smoothness property uses
Hausdorffness in the compact probes of the quasi-étale covering test and
in the compact test objects that carry admissible lifts.
Second, the admissible lifts are continuous in the sense of
`IsContinuousSemilinearAction`. This is the Library's affinoid-test
formulation of the continuity of §1.1, which the source defines through
the topology given by compact analytic domains and analytic functions on
them. Third, discreteness is required for every admissible lift, not only
for the canonical action of an open subgroup \(G_U\) in Definition 1.4.1.
The two tests agree when the canonical action is itself a lift on an open
subgroup and any two lifts agree after open restriction.
`SemilinearCompactQuasiEtaleActionLiftStatement` formulates existence and
agreement for admissible lifts.
`SemilinearActionLift.isDiscreteSection_of_agreeOn` transfers discreteness
between agreeing lifts.

Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.

The ordinary quasi-étale covering rule and the morphism of sites to the
étale site are in Berkovich, *Vanishing cycles for formal schemes*, Invent.
Math. 115 (1994), §3, printed p. 544 (PDF p. 6). That rule asks that each
point have a neighbourhood that is a finite union of images of affinoid
domains of the covering objects. The quasi-étale topology here is
`varyingFieldQuasiEtaleTopology`. For each arrow from a compact Hausdorff
test object, the pulled-back sieve must contain a finite jointly surjective
family with compact Hausdorff sources.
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
varying-field test. The closure arguments use the twisted compact-probe
topology and the supplied refinement instance.

Literature ID
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
