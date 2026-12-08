# Local regularization of the Kazhdan–Patterson Eisenstein series from three inputs

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationReduction` states
and proves, in the namespace `Langlands.KazhdanPatterson`,

`KPEisensteinLocalRegularizationReductionStatement :=
KPCoverFrechetContinuationStatement → KPEisensteinCenterCharacterStatement →
CoverUniformGrowthTaylorStatement → KPEisensteinLocalRegularizationStatement`

(universes `u`, `w`; the Taylor statement is used at universes `u` and `max u w`, the universe of
the cover). The theorem `kpEisensteinLocalRegularizationReduction` proves it by
`kpEisensteinLocalRegularization_of_inputs`, which takes the three hypotheses as arguments. The
three hypotheses are stated, and not proved, in
`Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs` (the first two) and
`Langlands.Covering.CentralCoverUniformGrowthTaylorStatement` (the third). The conclusion is
stated in `Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleReduction`: for
every section `f ∈ 𝓕₀(ω)` of finite level and every parameter `ν₁`, there are an open `W ∋ ν₁`, a
scalar `d` holomorphic on `W` and not identically zero near `ν₁`, and a family `G` holomorphic on
`W` with `d ν · Eis ν f = G ν` on `W ∩ U`, all of whose line jets `lineJet G ν e j` are smooth
metaplectic forms, with Borel constant term holomorphic on `W` and commuting with the line jets.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), registered as `bernstein-lapid-2024-meromorphic-continuation-eisenstein`:
  §3.1, journal p.192, the definition of a meromorphic function with values in a locally convex
  space (locally `g f = h` with `g ≢ 0` scalar and `h` holomorphic), and the Corollary at the end
  of §8.6, p.226: for the linear group and `K`-finite inducing data, a scalar denominator makes
  the Eisenstein series holomorphic near a point with values in a Fréchet space of functions of
  uniform moderate growth. On p.189 the extension to smooth, not `K`-finite, automorphic forms is
  left outside the paper. The analogue on the cover for all smooth finite-level sections is the
  hypothesis `KPCoverFrechetContinuationStatement`, not a result of the source. The proof below
  uses this form: continuous linear forms on that space (evaluations, enveloping derivatives at
  a point, Borel constant terms at a point) then commute with derivatives in the parameter.

## Results and proofs

- `exists_holomorphicNumerator_of_isMeromorphicOn`: let `F' : B → V` be meromorphic with domain
  of holomorphy `S` on an open set `B ⊆ ℂᵐ`, for a topological vector space `V`. Near every
  `ν₀ ∈ B` there are a connected open `W ⊆ B` containing `ν₀`, a scalar `q` holomorphic on `W`
  and not eventually zero at `ν₀`, and `k : ℂᵐ → V` with `ν ↦ φ (k ν)` holomorphic on `W` for
  every continuous linear form `φ`, such that `q ν • F' ν = k ν` for `ν ∈ S ∩ W`. The proof takes
  the local quotient from the definition of `IsMeromorphicOn` and extends `g` and `h` from the
  subtype `B` by `extendOpens`. If the extension of `g` were eventually zero at `ν₀`, the identity
  theorem on the connected set `W` (`eqOn_zero_of_isPreconnected_of_eventuallyEq_zero`) would make
  it vanish at the point where `g` is nonzero.

- `exists_lineTaylorCoefficient` (section `Core`): for a finite central covering
  `linearSchemeProjection p` and `L` of finite level, a weakly holomorphic `k : ℂʳ → 𝔉` on an open
  `W` has, at `ν ∈ W` along a direction `e`, the `j`-th derivative of `t ↦ k (ν + t • e)` at `0`
  as an element of `𝔉`. This is `CoverUniformGrowthTaylorStatement` applied to the curve
  `t ↦ k (ν + t • e)` on the open set `{t | ν + t • e ∈ W}`.

- `exists_localRegularization_of_frechet` (section `Core`): the general step. It assumes
  `CoverUniformGrowthTaylorStatement` (the premise `hI3`, used in step 5 through
  `exists_lineTaylorCoefficient`), and takes any topological group `E` with
  `p : E →* AdelicGL K r` open and continuous, `linearSchemeProjection p` a covering
  map and a finite central covering, a coefficient homomorphism `incl : A →* E`, a character `ε`,
  a rational lift `s` of `GL_r(K)` whose range is that of the lift `s₀` used by the Fréchet
  space, the height comparison of `exists_kpMatrixEmbedding`, a unipotent lift family `Ub` with a
  continuous compatible Borel lift `lb` and a covolume-one Haar measure on the adeles. Let `Φ ν`
  be a family of functions on `E` meromorphic in `ν` with domain of holomorphy `U`, genuine for
  `incl, ε` on `U`, on which each `z` of the centre acts by `χ_z ν` with `χ_z` entire, and given
  near `ν₁` by a meromorphic `F'` with values in `𝔉`. Then the conclusion of the local
  regularization holds for `Φ`, with `IsSmoothGenuineAutomorphicForm p incl ε s` as the notion of
  form. The proof:
  1. `exists_holomorphicNumerator_of_isMeromorphicOn` gives `W`, `q` and `k`; put
     `G ν = toF (k ν)`. Evaluation at `g` is a continuous linear form (`evalCLM`), so `G · g` is
     holomorphic on `W`.
  2. `q ν Φ ν g = G ν g` holds first on `W ∩ U ∩ image(S)` (`image(S)` the image of the domain
     of holomorphy `S ⊆ B` of `F'` in `ℂʳ`), by evaluating `q ν • F' ν = k ν` at `g` and using
     `F' ν = Φ ν` there. This set is dense in `W ∩ U`, since `S` is dense in `B` and `W ∩ U` is
     open; both sides are continuous on `W ∩ U`, so the identity holds on `W ∩ U`.
  3. Genuineness of `G ν` for `ν ∈ W`: the form `ev (incl a * g) - ε a • ev g` vanishes at `k x`
     for `x ∈ W ∩ U` by genuineness of `Φ`, hence on `W ⊆ closure (W ∩ U)` by continuity.
  4. Centre characters of `G ν` for `ν ∈ W`: the enveloping derivative at a point is a continuous
     linear form (`envelopingDerivativeCLM`). On `W ∩ U` it takes `k y` to `χ y G y g`, because
     `G y = q y • Φ y` and the derivative is linear (`envelopingDerivative_smul`, and
     `envelopingDerivative_zero` when `q y = 0`); by continuity this holds on `W`.
  5. Line jets: by `exists_lineTaylorCoefficient`, `lineJet G ν e j = toF x` for some `x : 𝔉`
     with `φ x` equal to the `j`-th line derivative of `φ ∘ k` for every continuous linear form
     `φ`. A form vanishing on `k(W)` therefore vanishes on `x`; with step 3 this makes `toF x`
     genuine. For the centre, the derivative of `z` at `g` applied to `x` is the `j`-th line
     derivative of `t ↦ G (ν + t e) g · χ_z (ν + t e)`, which the Leibniz rule
     (`LineJet.iteratedDeriv_mul_eq_sum`) writes as a combination of the jets
     `lineJet G ν e i`, `i ≤ j`. So the span of the centre translates of `toF x` lies in the span of
     finitely many jets and is finite-dimensional (`IsCenterFinite`). Continuity, invariance,
     finite level, smoothness and uniform moderate growth come from
     `Langlands.Covering.KazhdanPatterson.KPCoverUniformGrowthForms`.
  6. Borel constant term: `Λb g`, the Borel domain average at `g` (`borelDomainAverage`) composed
     with `toContinuousMapCLM`, is a continuous linear form equal to
     `borelConstantTerm Ub (toF x) g` (`borelConstantTerm_eq_borelDomainAverage`, using left
     invariance under the rational unipotent elements). So `ν ↦ borelConstantTerm Ub (G ν) g` is
     `Λb g ∘ k`, holomorphic on `W`, and applying `Λb g` to the jet element `x` of step 5 gives the
     commutation of the constant term with the line jets.

- `kpEisensteinLocalRegularization_of_inputs`: for the Kazhdan–Patterson data, with the
  topology `D.adelicTopology`, the proof chooses the embedding of `exists_kpMatrixEmbedding`, the
  smooth atlas `GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement` with
  `adelicDifferentialCommutator_of_smooth`, the Fréchet representative near `ν₁` from
  `KPCoverFrechetContinuationStatement`, a continuous compatible Borel lift
  (`exists_continuous_compatibleBorelLift`) and a covolume-one Haar measure
  (`exists_isCovolumeOneAdeleHaar`). Genuineness of `Eis ν f` on `U`: the flat family through the
  genuine section `f` is genuine, since `kpNumberFieldAdelicProjection D (inl a) = 1` and
  `flatBorelFamily_eq_borelIwasawaHeightCharacter`; so the series is genuine in the dominant
  chamber (`kpEisensteinSeries_isGenuine`), and the identity theorem for meromorphic functions
  (`IsMeromorphicOn.eq_of_eqOn_isOpen`) carries `Eis ν f (inl a * g) = Eis ν f g · ε a` from the
  nonempty open dominant region to `U`. The centre characters come from
  `KPEisensteinCenterCharacterStatement`. Then `exists_localRegularization_of_frechet` applies with
  `p = kpNumberFieldAdelicProjection D`, `incl = inl D.cocycle`, `s = σ`,
  `s₀ = kpCoverRationalLift D σ` (same range, `range_kpCoverRationalLift`) and the unipotent lift
  family `kpNumberFieldUnipotentLiftFamily`; the openness, continuity, covering and finite central
  covering properties are `kpNumberFieldAdelicProjection_isOpenMap`,
  `kpNumberFieldAdelicProjection_continuous`, `kpCoverProjection_isCoveringMap` and
  `isFiniteCentralCovering_kpCoverProjection`.
