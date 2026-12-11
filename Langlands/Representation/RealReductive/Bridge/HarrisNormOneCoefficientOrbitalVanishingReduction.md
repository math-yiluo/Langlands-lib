# Orbital vanishing for a Harris coefficient plus tests from the linear statement

The Harris statement `HarrisNormOneCoefficientOrbitalVanishingStatement D C` concerns a
discrete series `P₀` of the Harris group `G = D.rationalInvolution.Points ℝ` with central
character `χ⁻¹`. Let `b(g) = d ⟪x, P₀(g⁻¹) x⟫` be a normalized inverse coefficient of `P₀`,
and let `∑ a_f f` be a finite combination of centrally covariant Harris tests. The
statement says: if `t b + ∑ a_f f` pairs to zero on the norm-one group `G₁` with every
regular character function of every tempered `P` of central character `χ⁻¹`, then the
same combination of its regular orbital integrals vanishes.

The module proves this from the linear statement in split rank at most one,
`DiscreteSeriesCoefficientOrbitalDensityRankOneStatement`, applied to the real reductive
group `harrisSimilitude D C`. That statement is the only hypothesis of the main theorem. It
is `DiscreteSeriesCoefficientOrbitalDensityStatement` under the extra hypothesis
`HasSplitRankAtMostOne`, which `harrisSimilitude D C` satisfies by the theorem
`harrisSimilitudeSplitRankOne`. Three further inputs are used through their proofs:

- `CartanSubgroupRankOneStatement`, proved in the Library as
  `cartanSubgroupRankOneStatement`, of which part (c) is used: the regular set of `⁰G` is
  open and conull for Haar measure. It applies to `harrisSimilitude D C`, which satisfies
  `IsConnectedRealPoints` (`harrisSimilitudeConnectedRealPoints`) and has split rank at most
  one (`harrisSimilitudeSplitRankOne`). It is not a hypothesis of the main theorem;
- `HarrisSimilitudeRepresentationBridge D C`, proved in the Library as
  `harrisSimilitudeRepresentationBridge D C`, of which clause (ii) is used, a
  representation comparison: every topologically irreducible Hilbert representation of
  `G` on a separable space, admissible for the maximal compact subgroup of
  `harrisSimilitude D C`, is isometrically equivalent, by an intertwining isometry, to
  the action of a `RealRepresentation D C`. The Hilbert representations are taken in the
  universe of the spaces of `RealRepresentation`. It is not a hypothesis of the main
  theorem;
- `HarrisSimilitudeDiscreteSeriesStatement D C`, a discrete-series comparison, proved in the
  Library as `isDiscreteSeries_map_normOneZeroGroupEquiv_iff D C`: for a
  `RealRepresentation` on which the positive real scalars act by a character,
  `IsDiscreteSeries` on `⁰G` for the measure pushed forward along `normOneZeroGroupEquiv`
  agrees with `RealRepresentation.IsDiscreteSeries` on `G₁`. It is not a hypothesis of the
  main theorem.

The statement is the Harris form of the separation of regular orbital integrals by tempered
characters on a real reductive group, which the page of
`DiscreteSeriesCoefficientOrbitalDensityStatement` traces to
[Arthur, *Harmonic analysis of invariant distributions* (1978), Theorem 2 and Corollary (a),
p. 388](https://www.math.toronto.edu/arthur/pdf/haofinvariant.pdf). The module adds no
analytic input. It moves data between the Harris setting on `G₁` and the real reductive
setting on `⁰G`, which `normOneZeroGroupEquiv` identifies.

## Declarations

- `harrisSplitRestriction D C χ`: the restriction `χ_A` of `χ` to the split component of
  `harrisSimilitude D C`, which is central (`harrisSimilitude_splitComponent_le_center`).
- `harrisCentralZeroGroup D C`: the central elements of `⁰G`, as a subgroup of `⁰G`.
  `harrisCentralZeroCharacter D C χ` is the restriction `κ` of `χ` to it.
- `isCompact_harrisCentralZeroGroup`: this subgroup is compact. It is the image of the
  centre of `G₁` (`mem_center_normOne_iff`) under `normOneZeroGroupEquiv`, and that centre
  is compact (`isCompact_center_normOne`).
- `action_center_of_split_zero`: if the split component acts on a Hilbert representation
  by `χ_A⁻¹` and the central elements of `⁰G` act by `κ⁻¹`, then every central point `z`
  acts by `χ(z)⁻¹`. To see this, write `z` as its split part times its normalized part
  (`harrisSplitPart_mul_normalized`), the normalized part being central in `⁰G`, and split
  `χ(z)` in the same way (`center_eq_scalarCentral_mul_normalized`).
- `harrisScalarCentralHom D`: `scalarCentral` as a homomorphism `ℝˣ →* center G`.
  `harrisPositiveScalarInverseCharacter D χ` is the character `r ↦ χ⁻¹(scalarCentral r)` of
  the positive real scalars (note the inverse).
- `action_scalarPoint_eq_positiveScalarInverseCharacter`: a `RealRepresentation` of central
  character `χ⁻¹` acts on the scalar point of a positive real `r` by
  `harrisPositiveScalarInverseCharacter D χ r`.
- `action_center_of_hasCentralCharacter` and `hasCentralCharacter_of_action_center`:
  `HasCentralCharacter σ P.linearAction χ⁻¹` holds exactly when every central `z` acts
  by the scalar `χ(z)⁻¹`.
- `integral_finsupp_add_mul_eq_zero`: suppose `t ∫ BΘ + ∑ a_i ∫ F_i Θ = 0` and each
  `F_i Θ` is integrable. Then `∫ (∑ a_i F_i + t B) Θ = 0`. If `BΘ` is integrable, the
  integral splits linearly. If it is not, and `t = 0`, only the finite sum remains. If it
  is not and `t ≠ 0`, the integrand is not integrable, since otherwise `BΘ` would be.
  Its Bochner integral is then zero by convention.
- `harrisNormOneCoefficientOrbitalVanishing_of_density`: the main theorem, proved as
  follows.
- `harrisNormOneCoefficientOrbitalVanishingReduction`: the main theorem in the form of the
  implication `HarrisNormOneCoefficientOrbitalVanishingReductionStatement D C` (module
  `Langlands.Representation.RealReductive.Bridge.HarrisNormOneCoefficientOrbitalVanishingReductionStatement`).

## Proof of the main theorem

Fix `χ`, a Haar measure `μ` on `G₁`, the discrete series `P₀`, the coefficient data
`x, d`, the coefficients `t, a`, a regular semisimple `γ` and orbital measures `O`. Let
`μ'` be the pushforward of `μ` to `⁰G`, a Haar measure by
`isHaarMeasure_map_normOneZeroGroupEquiv`. The real reductive group has split rank at most
one (`harrisSimilitudeSplitRankOne`), which turns the rank-one hypothesis into
`DiscreteSeriesCoefficientOrbitalDensityStatement (harrisSimilitude D C)`, and it satisfies
`IsConnectedRealPoints` (`harrisSimilitudeConnectedRealPoints`): its image is the whole hull,
and the hull lies in the Zariski closure of its identity component. This does not say that
the group is topologically connected; in signature `(1,1)` at a single real place the
multiplier takes both signs. `χ` is continuous
(`RealRepresentation.continuous_centralCharacter`), hence so are `χ_A` and `κ`.

The linear statement is applied to these data:

- the representation `harrisHilbertRepresentation D C P₀`. It is irreducible because
  `P₀` is, and a discrete series on `⁰G` by the discrete-series comparison
  `isDiscreteSeries_map_normOneZeroGroupEquiv_iff`. The split
  component acts by `χ_A⁻¹` and the central elements of `⁰G` by `κ⁻¹`, by
  `action_center_of_hasCentralCharacter`.
- the normalized inverse coefficient of `x`. `x` is finite for the maximal compact
  subgroup of `harrisSimilitude D C` because `finitePart_harrisSimilitude_eq` identifies
  these vectors with the finite part of `P₀`. The Schur integrals move along the
  measurable equivalence `normOneZeroGroupEquiv` (`integrable_map_equiv`,
  `integral_map_equiv`).
- the test `φ = ∑ a_f f`. It lies in `TestFunction (harrisSimilitude D C) χ_A` as a
  combination of the tests `harrisSimilitudeTestFunction D C f`. It is `κ`-covariant
  because each `f` is centrally covariant.
- the coefficient `t`; the image of `normalized σ γ` under `normOneZeroGroupEquiv`, which is
  regular by `harrisSimilitude_isRegular_normalized`; and the orbital measures
  `harrisOrbitalMeasureData D C O`.

Its conclusion is the vanishing of the orbital integral on `⁰G` of `φ + t b`. By
`orbitalIntegralOn_harrisCoefficient_add_tests` this is the required combination of
Harris orbital integrals.

It remains to check the hypothesis of the linear statement. Let `τ` be an irreducible
tempered representation on which the split component acts by `χ_A⁻¹` and the central
elements of `⁰G` by `κ⁻¹`, with a regular character function `Θ` on `⁰G`.

1. `τ` acts on a separable space (`HilbertRepresentation.separableSpace_of_isIrreducible`,
   since `G` is second countable). It is admissible for the maximal compact subgroup
   (`isAdmissible_of_isIrreducible_isUnitaryOnZeroGroup`). The representation comparison
   gives a `RealRepresentation` `P` and an intertwining isometry `e` from `τ` to `P`.
2. By `action_center_of_split_zero`, transported along `e`, the central character of `P`
   is `χ⁻¹`. Temperedness moves along `e` (`isTempered_of_linearIsometryEquiv`) and then
   to `G₁` (`isTempered_map_normOneZeroGroupEquiv_iff`).
3. Let `Θ₁ = Θ ∘ normOneZeroGroupEquiv` on `G₁`. Part (c) of
   `cartanSubgroupRankOneStatement` makes the regular set `U` of `G₁` open and `μ`-conull
   (`ae_of_ae_map`). `Θ₁` is
   continuous on `U`. For every Harris test `f`, `f Θ₁` is integrable and the trace of
   `τ(f)` on `G₁` is `∫ f Θ₁` (`hasTraceOn_map_normOneZeroGroupEquiv_iff`); the same holds
   for `P` by `hasTraceOn_of_linearIsometryEquiv`.
4. For a norm-one central `z`, `eqOn_mul_of_hasTraceOn` gives `Θ₁(z g) = χ(z)⁻¹ Θ₁(g)`
   on `U`, using `isRegular_mul_iff_of_mem_center` for `z U ⊆ U`. Hence the extension
   `harrisRegularCharacterExtension C χ Θ₁` is a regular character function of `P`
   (`isRegularCharacterFunction_harrisRegularCharacterExtension`).
5. The Harris hypothesis applied to `P` and this extension gives
   `t ∫ b Θ₁ + ∑ a_f ∫ f Θ₁ = 0`, since the extension agrees with `Θ₁` on `U`, hence
   `μ`-almost everywhere (`harrisRegularCharacterExtension_normOne`).
   `integral_finsupp_add_mul_eq_zero` turns this into `∫ (φ + t b) Θ₁ dμ = 0`, which is the
   required `∫ (φ + t b) Θ dμ' = 0` after `integral_map_equiv`.
