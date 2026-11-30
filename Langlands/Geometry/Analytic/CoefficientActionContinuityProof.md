# Proof: continuity of coefficient actions on analytic scalar extensions

The theorem
`Langlands.Analytic.SpaceOverField.coefficientActionContinuityStatement`
proves the unchanged proposition
`Langlands.Analytic.SpaceOverField.CoefficientActionContinuityStatement.{u, v, z}`
of the module `Langlands.Geometry.Analytic.CoefficientActionContinuityStatement`.
Its module is `Langlands.Geometry.Analytic.CoefficientActionContinuityProof`.

The statement says the following. Let `e : K ⟶ L` be an isometric embedding of
complete ultrametric fields and `X` an analytic space over `K` with Hausdorff
underlying space. Let `φ : G →* CoefficientAutomorphisms e` be a homomorphism from
a topological group all of whose orbit maps `g ↦ coefficientFieldMap (φ g) a` are
continuous. Then `(coefficientAnalyticAction e X).comp φ` satisfies
`IsContinuousSemilinearAction`. Unfolded: for every affinoid probe `U` of the
scalar extension (`SemilinearAffinoidProbe`), every function `s` in the algebra of
its greatest chart and every `ε > 0`, the test `U.IsNearIdentity (ρ g) s ε` holds for
all `g` in a neighbourhood of `1`.

The proof does not use the Hausdorff hypothesis. The theorem depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Outline of the proof

The space `X` is the localization of a compatible atlas presentation `A`
(`CompatibleAtlasPresentation.localizedObjectEquiv` is surjective). Its scalar
extension is then the localization of `B = (compatibleExtend e).obj A`. Fix a probe
`U`, a function `s` and `ε > 0`.

1. **Reduction to a chart domain.** The Library theorem
   `exists_iso_saturatedChartProbe` gives an index `i` of the saturated atlas of `B`
   and an isomorphism from the atlas of `U` to that of the saturated chart probe
   `saturatedChartProbe B i`. The isomorphism commutes with the arrows into the
   scalar extension. These saturated indices are, definitionally, the local
   domains of the scalar-extended atlas. The proof therefore replaces the
   saturated chart probe by `chartDomainProbe e A i`. This probe has the same index,
   but its atlas is the chart domain `scalarExtendedChartDomain e A i` of the module
   `GroundFieldExtensionCoefficientChartRestriction`, with that domain's greatest
   chart. Its inclusion is the localization of
   `scalarExtendedChartDomainInclusion e A i`. The two probes have the same arrow
   (`chartDomainProbe_arrow`). The Library theorem
   `SemilinearAffinoidProbe.isNearIdentity_of_intertwiningIso` then transports the
   test on `chartDomainProbe e A i` for the transported function `t` to the test on
   `U` for `s`, with identity intertwining map. It remains to prove the test on the
   chart-domain probe near `1` (`chartDomainProbe_eventually_isNearIdentity`).

2. **The coefficient lift restricts to the chart domain.** Let `τ` be a coefficient
   automorphism with `τ⁻¹` in the section subgroup
   `scalarExtendedChartCoverSectionSubgroup e A i c` of a finite rational cover `c`
   of the chosen domain. The Library map `coefficientChartDomainRestriction e A i c τ`
   from the chart domain to its scalar extension along `coefficientFieldMap τ⁻¹`
   is compatible. By `coefficientChartDomainRestriction_comp_inclusion`, its
   localization commutes with the probe inclusion and `coefficientLiftMap`
   (`chartDomainProbe_square`). By `coefficientLift_eq_homMk`, the action of `τ` is
   `homMk (coefficientFieldMap τ⁻¹) (coefficientLiftMap e X τ)`. Its inverse is the
   action of `τ⁻¹`, which has the same form. The subgroup also contains `τ⁻¹⁻¹`, so
   both directions restrict.

3. **From restrictions to the near-identity test.** This step is a general lemma
   about a probe `U` of a fixed-field space `withField M Z`
   (`SemilinearAffinoidProbe.isNearIdentity_of_fibreRestriction`). Suppose an
   automorphism `σ` has `σ.hom = homMk d m` and `σ.inv = homMk d' m'`, and
   compatible maps `r`, `r'` of the atlas of `U` into its scalar extensions along
   `d`, `d'` commute, after localization, with the inclusion of `U` and with `m`,
   `m'`. Then `fibreRestrictionHom d r = homMk d (localization of r)` commutes with
   the probe arrow and `σ.hom` (`fibreRestrictionHom_comp_arrow`, from
   `homMk_fixedFieldAnalyticInclusion_square`), and likewise for `r'` and `σ.inv`.
   The probe arrow is a monomorphism, so the two endomorphisms are mutually inverse
   and form an automorphism `a` of the probe that intertwines `σ`. The Library
   theorem `SemilinearAffinoidProbe.isNearIdentity_of_boundedPullback` reduces the
   test to a spectral bound for `U.boundedPullback a.hom s - s`. The strong
   representative of `fibreRestrictionHom d r` is `r` itself, because
   `greatestTargetHomEquiv` sends `r` to its localization
   (`strongRepresentative_fibreRestrictionHom`). Hence this bounded pullback is the
   greatest-chart pullback of `r` after the scalar embedding
   (`boundedPullback_fibreRestrictionHom`). On the chart-domain probe this is,
   definitionally, `coefficientChartDomainSectionPullback e A i c τ`
   (`chartDomainProbe_isNearIdentity`).

4. **The spectral bound near the identity.** Let `c` be the chosen finite rational
   cover `PresentedAffinoidAlgebra.Domain.finiteRationalCoverData` of the represented
   domain, and let `J = scalarExtendedChartCoverSectionOpenSubgroup e A i c φ`. This
   open subgroup of `G` consists of the `h` with `φ h` in the section subgroup. For
   `h ∈ J`, the Library theorem
   `coefficientChartDomainSectionPullback_eq_openDomainSectionMap` identifies the
   pullback for `τ = (φ h)⁻¹` with `openDomainSectionMap … h`.
   `PresentedAffinoidAlgebra.GroundFieldExtension.eventually_spectral_displacement_le`
   (module
   `Langlands.Geometry.Analytic.GeneralizedAffinoid.GroundFieldExtensionDomainSections`)
   says that the displacement
   `x (openDomainSectionMap … h s - s)` is at most `ε` at every point `x` of the
   Banach spectrum, for `h` near `1` in `J`. `J` is open, so its inclusion maps the
   neighbourhood filter of `1` in `J` onto that of `1` in `G`. Composing with the
   continuous inversion of `G` gives: for `g` near `1`, `g⁻¹ ∈ J` and the bound holds
   for `τ = (φ g⁻¹)⁻¹ = φ g`. Step 3 then gives the test for `φ g`.

## Declarations

All in the namespace `Langlands.Analytic.SpaceOverField`:

- `homMk_fixedFieldAnalyticInclusion_square`: a commuting square in one analytic
  fibre gives a commuting square of field-changing arrows with the same field map.
- `SemilinearAffinoidProbe.fibreRestrictionHom`,
  `SemilinearAffinoidProbe.fibreRestrictionHom_comp_arrow`,
  `SemilinearAffinoidProbe.strongRepresentative_fibreRestrictionHom`,
  `SemilinearAffinoidProbe.boundedPullback_fibreRestrictionHom`,
  `SemilinearAffinoidProbe.isNearIdentity_of_fibreRestriction`: step 3, for an
  arbitrary probe of a fixed-field space.
- `CoefficientActionContinuity.scalarExtendedChartDomainInclusion_eq_strongInclusion`:
  the chart-domain inclusion equals `saturatedChartStrongInclusion B i`. Both are
  compatible strong maps out of a presentation with all local domains and have the
  same pullback to the parent chart, so
  `AffinoidAtlasPresentation.CompatibleStrongHom.fromChartPullback_eq` identifies
  them. `CoefficientActionContinuity.localizationFunctor_map_scalarExtendedChartDomainInclusion`
  is its localized form.
- `CoefficientActionContinuity.saturatedIndex`,
  `CoefficientActionContinuity.chartDomain_isAffinoidDomain`,
  `CoefficientActionContinuity.chartDomainProbe`,
  `CoefficientActionContinuity.chartDomainProbe_arrow`: the chart-domain probe of
  step 1. Its affinoid-domain field comes from that of the saturated chart probe
  through the equality of inclusions.
- `CoefficientActionContinuity.chartDomainProbe_square`,
  `CoefficientActionContinuity.chartDomainProbe_isNearIdentity`: steps 2 and 3 on
  the chart-domain probe.
- `CoefficientActionContinuity.chartDomainProbe_eventually_isNearIdentity`: step 4.
- `coefficientActionContinuityStatement`: the theorem.

## Sources

V. G. Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115 (1994),
539–571, registered as `berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`, §6, printed
pp. 557–560. Proposition 6.4 states the continuity of the Galois action on the
scalar extension to the completion of an algebraic closure, and its proof on p. 560
derives it from Lemma 6.6(iv). The page of the statement module explains how the
Lean statement generalizes this.

The Lean proof is an internal derivation from the Library results named above, and
its route differs from Berkovich's. Probes are reduced to chart domains of the
scalar-extended atlas through the isomorphism `exists_iso_saturatedChartProbe`, not
through Proposition 6.1. The estimate on a chart domain comes from the continuity in
the group variable of the bounded section operators `openDomainSectionMap`, not from
the uniform homeomorphism of Lemma 6.6(iv).
