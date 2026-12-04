# Smooth unramified Galois cohomology of the local analytic CM levels

All declarations are in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`.

For a level of the local analytic CM tower over the finite-place completion
\(F_v\), this module restricts étale sheaves to Hausdorff étale test objects,
extends scalars to the completed maximal unramified extension with the action
of the unramified Galois group, and takes smooth cohomology. Applied to the
Harris coefficient system, this gives an inverse system of smooth
representations of \(\operatorname{Gal}(F_v^{\mathrm{nr}}/F_v)\) in each
degree.

## Setting

The module works in the setting of `HarrisTaylorCMUnramifiedSemilinearGSpaceTower`.
It fixes the unitary data `D`, the CM signature charts `C`, the explicit
statements `preservation`, …, `htor` taken as hypotheses by the represented CM
tower, a proof `q` of `CMRepresentabilityStatement` (smooth projective
representing schemes, `IsHProjective`, at every small level; this module does
not prove it), and a finite place `v` of the CM field `F`. `K₀` is \(F_v\) with
the norm `unramifiedBaseNormedField v`, as the complete ultrametric field
`unramifiedBaseAnalyticField v`. `unramifiedAnalyticFieldInclusion v` is its
isometric embedding into the completion of the maximal unramified extension,
and `UnramifiedGaloisGroup v` is the Galois group of the maximal unramified
algebraic extension of \(F_v\), with its Krull topology. All fields and atlas
indices are in universe zero; the étale sheaves of modules on a level have
values in `ModuleCat.{1}`.

For a small CM level `U`, the level of `cmUnramifiedBaseAnalyticTower` is the
saturated analytification over `K₀` of the represented level, and the level
of `cmUnramifiedCompatibleBaseAnalyticTower` is its inverse saturation. Its
étale topology is written with the norm instance `unramifiedBaseNormedField v`
passed explicitly, as in the module `HarrisTaylorCMUnramifiedAnalyticTower`.

## Hausdorff levels and restriction

`cmUnramifiedFixedFieldBase U` is the level `U` of
`cmUnramifiedCompatibleBaseAnalyticTower`, as an object of
`(fixedFieldHausdorffProperty.{0, 0} K₀).FullSubcategory`; it is Hausdorff by
`cmUnramifiedCompatibleBaseAnalyticTower_t2Space`. It takes no hypothesis
beyond the setting.

`cmUnramifiedHausdorffEtaleRestriction U B`, for any category `B`, is the
functor from sheaves on the étale site of the level `U` of
`cmUnramifiedBaseAnalyticTower`, with values in `B`, to sheaves on
`fixedFieldHausdorffTopology etale (cmUnramifiedFixedFieldBase U)`. It is
`saturationInverseEtaleRestriction` from `FixedFieldHausdorffEtaleRestriction`.
It restricts a sheaf to Hausdorff étale test objects over the compatible
level, viewed in the saturated level through the counit of the saturation
equivalence. The covering rule on the input étale site is joint surjectivity,
as in Berkovich (1993), §4.1, p. 82. The choice of Hausdorff tests uses the
convention of the `Equish_1996` manuscript, §1.1, pp. 1–2.

## Smooth cohomology of a sheaf

The next two declarations take in addition

- `hc : CoefficientActionContinuityStatement.{0, 0, 0}` (proved in the Library
  as `coefficientActionContinuityStatement`)
- `hE : GroundFieldExtensionEtaleStatement.{0, 0, 0}` (proved in the Library as
  `SaturatedAtlasPresentation.groundFieldExtensionEtale`)
- an instance `refinements` stating that `semilinearCompactLiftSystem` of the
  action at level `U` of `cmUnramifiedSemilinearGSpaceTower` has finite
  equivariant refinements for `varyingFieldTwistedQuasiEtaleTopology`

The theorem `coefficientCompactLiftSystem_hasFiniteEquivariantRefinements`
in `Cohomology.CoefficientSemilinearSmoothCohomology` supplies the refinement
instance from `SemilinearCompactQuasiEtaleActionLiftStatement` and
`SemilinearCompactQuasiEtaleLiftCompatibilityStatement`. Those hypotheses
give lifts to compact Hausdorff tests on open subgroups, agreement of lifts
after shrinking, and compatibility along arrows.

The semilinear Galois space at level `U` of `cmUnramifiedSemilinearGSpaceTower`
is by definition the image of `cmUnramifiedFixedFieldBase U` under
`coefficientSemilinearExtension` for the embedding
`unramifiedAnalyticFieldInclusion v`, the group `UnramifiedGaloisGroup v` and
the action `unramifiedIsometricGaloisAction v`, so `refinements` is the
hypothesis required by `coefficientSmoothCohomology` at this space.

For a commutative ring `R : Type` and a degree `d`,
`cmUnramifiedSmoothCohomology U R d` is a functor from étale sheaves of
`ULift R`-modules (in `ModuleCat.{1} (ULift.{1, 0} R)`) on the level `U` of
`cmUnramifiedBaseAnalyticTower` to `SmoothRep.{1, 0, 1} (ULift R)` of
`UnramifiedGaloisGroup v`. It is `cmUnramifiedHausdorffEtaleRestriction`
followed by `coefficientSmoothCohomology` (module
`Cohomology.CoefficientSemilinearSmoothCohomology`) for that embedding,
group and action, with the orbit continuity
`unramifiedIsometricGaloisAction_orbitContinuous v`, `hE`, the base
`cmUnramifiedFixedFieldBase U` and the ring `ULift R`. That functor takes the
inverse image to the twisted compact-probe site of the scalar extension, its
discrete part (the smooth sheaf) and the `d`-th right derived functor of
smooth global sections. The coefficient ring is replaced by its copy
`ULift R` in universe one because the smooth sheaf categories over this site
are defined for rings in that universe.

## The Harris coefficient system

`cmUnramifiedHarrisSmoothCohomology d` takes in addition the data of
`cmFieldHarrisAnalyticLiftedCoefficientSystem` (module
`HarrisTaylorCMAnalyticCoefficientCohomology`): a proof `hSmall` of
`StrongEtaleSmallIndexComparisonStatement` (proved in the Library as
`SaturatedAtlasPresentation.strongEtaleSmallIndexComparison`), finiteness of
`A` over \(\mathbb Q\), a number field `K`, an algebraic representation `ρ` of
`D.rationalInvolution.baseChange K` on a finite-dimensional `K`-vector space
`W`, a finite place `p` of \(\mathbb Q\), a natural number `m ≠ 0`, proofs of
`RelativeDualSchemeExistenceStatement` and
`RelativeDualSchemeGeometryStatement`, and the coarse rigidity
`CMGeometricCoarseRigidity` at `U`. It is the functor
`ℕᵒᵖ ⥤ SmoothRep.{1, 0, 1} (ULift (HarrisCoefficientIntegers K p)) (UnramifiedGaloisGroup v)`
obtained by composing `cmFieldHarrisAnalyticLiftedCoefficientSystem` at the
local field \(F_v\) with the norm `unramifiedBaseNormedField v` with
`cmUnramifiedSmoothCohomology U (HarrisCoefficientIntegers K p) d`. Its terms
are the smooth cohomology representations of the analytic Harris coefficient
sheaves of the inverse system, and its transition maps are induced by all the
coefficient reductions.

## Sources

M. Harris, *Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39 (1999), 299–318, registered as
`harris-1999-cohomological-automorphic-forms-525a222c4489ee9d`, §4, p. 309:
the rigid-analytic isomorphism (4.3) has on its Shimura side the level
\(K(N,m)\) Shimura variety base-changed to the completed maximal unramified
extension \(F^{\mathrm{nr}}\) of \(F_v\). The coefficient sheaves and their
reductions occur at and after (4.9), p. 311. Proposition 4.4, pp. 309–310,
takes étale cohomology of the Shimura variety after the further base change to
\(\bar F\), which in the convention of M. Harris, *Supercuspidal
representations in the cohomology of Drinfel'd upper half spaces; elaboration
of Carayol's program*, Invent. Math. 129 (1997), 75–119, registered as
`harris-1997-drinfeld-cohomology`, §2, pp. 89–90, is an algebraic closure of
\(F^{\mathrm{nr}}\).

V. G. Berkovich, *Étale cohomology for non-Archimedean analytic spaces*,
Publ. Math. IHÉS 78 (1993), 5–161, registered as
`berkovich-1993-etale-cohomology`, §4.1, printed p. 82 (PDF p. 79),
defines the ordinary étale topology by jointly surjective families.

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
retained `Equish_1996` manuscript, registered as
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`).
Section 1.1, pp. 1–2, gives the Hausdorff convention. Section 1.2, pp. 3–5,
constructs the inverse image along a morphism of spaces with operators
and \(H^q(X\{G\},\mathcal F)\) by deriving smooth sections with values in
discrete \(G\)-modules. Example 1.2.1(ii), pp. 3–4, uses the scalar extension
to the completion of an algebraic closure with its absolute Galois group.

The definitions specialize the Library's twisted compact-probe model to
the represented CM levels after scalar extension to the completed maximal
unramified field. They give degreewise smooth cohomology and its inverse
diagram for the Harris torsion reductions. Identification with Berkovich's
\(H^q(X\{G\},\mathcal F)\) requires a comparison of the sheaf categories
compatible with their smooth global section functors. Comparison with
ordinary étale cohomology and passage to the adic limit are separate steps.
