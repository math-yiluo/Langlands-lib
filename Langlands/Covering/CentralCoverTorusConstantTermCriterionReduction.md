# The constant-term criterion for torus Eisenstein series from two inputs

The module `Langlands.Covering.CentralCoverTorusConstantTermCriterionReduction` states

`CoverTorusConstantTermCriterionReductionStatement.{u, v} :=
CoverTorusConstantTermDetectionStatement.{u, v} → CoverTorusContinuedConstantTermStatement.{u, v} →
CoverTorusConstantTermCriterionStatement.{u, v}`

and proves it (`coverTorusConstantTermCriterionReduction`, through
`coverTorusConstantTermCriterion_of_inputs`). The target, the constant-term criterion for split
torus inducing data on finite central coverings, is stated in
`Langlands.Covering.CentralCoverTorusIntertwiningSingularities`. The two hypotheses are stated,
and not proved, in `Langlands.Covering.CentralCoverTorusConstantTermDetection` (detection by the
constant term along `P`; Mœglin–Waldspurger I.3.4 with II.1.7 and IV.1.9 (b), (d)) and
`Langlands.Covering.CentralCoverTorusContinuedConstantTerm` (the continued constant term along
`P`; Mœglin–Waldspurger II.1.7 (i) and IV.1.9 (c)). The rest of the proof uses results proved in
the Library.

The criterion: given a compact-finite section `φ`, a continuation `E'` of its Eisenstein series
in the Fréchet form `IsCoverEisensteinFrechetContinuation`, and a set `D` of parameters open and
dense in every linear coordinate system on which the intertwining operators of `φ` continue
holomorphically (`CoverTorusIntertwiningContinuationOn … {φ} D`), there is a continuation `E''`
with `IsCoverSmoothEisensteinContinuationOn … φ E'' D`. The proof follows Steps 1–4 of "The
argument" on the page of `Langlands.Covering.CentralCoverTorusIntertwiningSingularities`, with
the division along complex lines of `Langlands.Analysis.Meromorphic.LineJetDivision` in place of
the root-hyperplane expansion and Hartogs's theorem of Step 2.

## Generic lemmas

- `exists_flatNumerator_of_isMeromorphicOn`: a function meromorphic on an open subset `B` of
  `ℂⁿ` (`IsMeromorphicOn`, Bernstein–Lapid §3.1) is near every point of `B` equal, on its domain
  of holomorphy, to a weakly holomorphic function on `ℂⁿ` divided by a scalar holomorphic
  function with nonzero germ at the point. The local data of meromorphy are extended from the
  subtype by zero (`extendOpens`), and the identity theorem on the connected neighbourhood gives
  the nonzero germ. The same argument proves
  `Langlands.KazhdanPatterson.exists_holomorphicNumerator_of_isMeromorphicOn`.
- `exists_local_extension_of_detection`: let `V` be a space in which weakly holomorphic curves
  have Taylor coefficients, `ev x` continuous linear forms, `CT` an operation on functions with
  `y ↦ CT (x ↦ ev x w) y` given by continuous linear forms `ct y`. Let `f` be meromorphic on an
  open `W ⊆ ℂⁿ` with domain `Dm` and observations `ev x (f t) = c(t)(x)` on `Dm`. Suppose that
  `CT (c t) = Ψ t` on `Dm ∩ Ω` with `Ψ` holomorphic on an open `Ω`, and that `CT` detects the
  line jets of every local regularization `Gr = q c` (the form of
  `CoverTorusConstantTermDetectionStatement`). Then near every point of `W ∩ Ω` the family `c`
  agrees on `Dm` with a family holomorphic in the parameter.

  Proof. Write `q • f = k` near the point with `k` weakly holomorphic
  (`exists_flatNumerator_of_isMeromorphicOn`), and take a ball `B₁` inside the domain of `k` and
  inside `Ω`. Apply `exists_lineJet_division` to `Gr t x = ev x (k t)`,
  `Gc t y = ct y (k t)`, `a = 1` and `p = q` on `B₁`. Divisibility of the companion: on the dense
  subset `Dm ∩ B₁`, `Gc t y = q(t) CT(c t)(y) = q(t) Ψ(t)(y)`, by linearity of `ct y` and
  `q • f = k`; both sides are continuous on `B₁`. Detection: for a point, a direction and
  coefficients `b_i`, the Taylor coefficients `w_i ∈ V` of `t ↦ k(ν + t v)` satisfy
  `ev x w_i = lineJet Gr ν v i x` and `ct y w_i = lineJet Gc ν v i y`; so the vanishing of
  `∑ b_i lineJet Gc ν v i` says that `CT` of `x ↦ ev x (∑ b_i w_i) = ∑ b_i lineJet Gr ν v i x`
  vanishes, and the detection hypothesis gives the vanishing of `∑ b_i lineJet Gr ν v i`. The
  division theorem gives `H`, holomorphic near the point, with `q H = Gr`. Where `q ≠ 0` on `Dm`,
  `H = c`; this set is dense in the open set `Dm ∩ O` (`subset_closure_inter_ne_zero`), and both
  sides are continuous there.
- `exists_frechetGerms_on_commonDomain`: let `c` be a family of functions on the covering,
  parametrized by a finite-dimensional complex vector space, which near every point of every
  linear coordinate system is the value of a meromorphic germ in a space of uniform moderate
  growth of finite level, on that germ's own domain of holomorphy, with a property `Q` there.
  Then there is `U₁`, open and dense in coordinates (`IsOpenDenseInCoordinates`), on which `c`
  has the property `Q`, and in every coordinate system `c` has local germs whose domain of
  holomorphy is the part of `U₁` in the chart.

  Proof. In one coordinate system `e₀`, `U₁` is the image of the union `Ω` of the domains of
  the chosen germs; it is open and dense, and `c(e₀ s)(x)` is holomorphic on `Ω` because it is
  an evaluation of a germ there (`Langlands.Analysis.IsMeromorphicOn.hasLocalDenominators_of_eqOn`).
  In another coordinate system `e`, `e⁻¹ U₁` is the preimage of `Ω` under the linear
  homeomorphism `e₀⁻¹ ∘ e`. Each germ in `e` is then enlarged to the domain of holomorphy
  `e⁻¹ U₁` by `Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations`, with
  the observations the evaluations at points of the covering (`UniformGrowthFrechetSpace.evalCLM`,
  which separate points by `UniformGrowthFrechetSpace.toFun_injective`) and the Taylor
  coefficients of `coverUniformGrowthTaylor`.

## Proof of the reduction

Fix the data of the criterion, `φ`, `E'`, `D` and the hypothesis on the intertwining
operators. The parameter space `X^*(P) ⊗ ℂ` is finite-dimensional
(`ParabolicRootPresentation.rationalCharacters_free_finite`).

1. **A domain of holomorphy for `E'`.** `IsCoverEisensteinFrechetContinuation` gives local
   Fréchet germs with automorphic values on their domains.
   `exists_frechetGerms_on_commonDomain` gives `U₁`, open and dense in coordinates, on which
   `E'` has automorphic values (`IsCoverAutomorphicFunctionOn`), and germs with domain of
   holomorphy `U₁` in every chart. By `isMeromorphicInCoordinatesOn_of_frechetGerms`,
   `E'` is a continuation of the Eisenstein series with domain of holomorphy `U₁`
   (`IsCoverMeromorphicContinuationOn`).
2. **The constant term along `P`.** `CoverTorusContinuedConstantTermStatement` gives `π'` and the
   Weyl conjugations `(w_i, c_i)` with conjugate inducing data. For each `i` the hypothesis
   `CoverTorusIntertwiningContinuationOn` (with `Q = P`, `V = U`, `ι_V = ι_U` and the same
   compact subgroup) gives a continuation `Mc_i` of `M(w_i, λ)φ` with domain of holomorphy `D`.
   Put `Ψ(λ)(x) = ∑_i m_P(π(x))^{w_i λ} Mc_i(λ)(x)`. The statement gives
   `(E'(λ))_P = Ψ(λ)` for `λ ∈ U₁ ∩ D`, and `Ψ(·)(x)` is holomorphic on `D` in coordinates
   (`IsIwasawaCompact.differentiable_heightPower`).
3. **Local holomorphic extensions.** In a coordinate system `e`, at a point `s₁` with
   `e(s₁) ∈ D`, `exists_local_extension_of_detection` is applied to the germ of step 1, with
   `ev x` the evaluation, `CT = coverParabolicConstantTerm iU hU jU`, `ct y` the continuous
   linear form `UniformGrowthFrechetSpace.constantTermEvaluation` for the restricted lift of `ι_U`
   (`IsUnipotentLift.comp_inclusion_adelicPointsRange`; the rational quotient of `U` is compact by
   `AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent`), `Ω = e⁻¹ D` and `Ψ ∘ e`.
   The detection hypothesis is `CoverTorusConstantTermDetectionStatement` for the continuation
   `E'` with domain `U₁`. This gives an open `O ∋ s₁` inside `e⁻¹ D` and a family `Hx`
   holomorphic on `O` with `Hx(t) = E'(e t)` whenever `e t ∈ U₁`.
4. **The continuation `E''`.** In the coordinate system `e₀` of the chosen basis, `E''(λ)` is the
   value at `e₀⁻¹ λ` of the local extension of step 3 at `e₀⁻¹ λ` when `λ ∈ D`, and `E'(λ)`
   otherwise. Two holomorphic families that agree with `E'` on the dense part of `U₁` agree on
   the intersection of their (open) domains, so in every coordinate system `E'' ∘ e` coincides
   near every point of `e⁻¹ D` with the local extension there; in particular `E''(·)(x) ∘ e` is
   holomorphic on `e⁻¹ D`. Moreover `E'' = E'` on `U₁`.
5. **The conditions of `IsCoverSmoothEisensteinContinuationOn`.**
   - *Fréchet representatives.* The germs of `E'` with domain `U₁` are enlarged to the domain of
     holomorphy `e⁻¹ D` by `exists_isMeromorphicOn_of_observations`, with the evaluations as
     observations and `E''(e ·)(x)` as the holomorphic observation functions; on `U₁ ∩ D` these
     agree with the germs because `E'' = E'` there.
   - *Meromorphy.* `isMeromorphicInCoordinatesOn_of_frechetGerms` applied to these germs.
   - *Agreement with the series.* `exists_regular_differentiableOn_eisensteinSeries` gives a
     region of regular parameters on which the series is holomorphic. For `λ` regular for the
     larger of this threshold and that of `E'`: if `λ ∉ D`, `E''(λ) = E'(λ)` is the series; if
     `λ ∈ D`, the local extension and the series are holomorphic on the open set of regular
     points of the extension's domain (`isOpen_setOf_isRegularParameter`) and agree on its dense
     part in `U₁`, where both equal `E'`.
   - *Smooth automorphic values on `D`.* The value `E''(λ)` is the function of an element of a
     space of uniform moderate growth, the germ at `e₀⁻¹ λ`. It is center-finite by
     `forall_isCenterFinite_of_frechetGerms` (module `Langlands.Covering.CentralCoverTorusCenterFinite`),
     since `E'' = E'` is automorphic, hence center-finite, on `U₁ ∩ D` and `U₁` is open and dense
     in coordinates; `UniformGrowthFrechetSpace.isCoverSmoothAutomorphicFunctionOn_toFun` then
     gives a smooth automorphic function.

## Relation to the literature

Mœglin–Waldspurger prove holomorphy of the continued Eisenstein series where the constant terms
are holomorphic by the argument of IV.1.9–IV.1.11 (printed pp.140–141), with I.3.4 (printed
p.45) applied to the most singular Laurent coefficient along a root hyperplane. The two input
statements carry these results for split torus data on finite central coverings; the reduction
replaces the Laurent expansion along hyperplanes by division along complex lines, which needs no
information on the shape of the singular set.
