import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness
import Langlands.Representation.NormalizedIntertwining.PairFactorExistenceProof
import Langlands.Representation.NormalizedIntertwining.RefinementNormalizingFactors
import Langlands.Representation.NormalizedIntertwining.RefinementPresentationPullback

/-! # Pointwise comparison of normalized intertwining operators under refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory Plancherel.UnramifiedOperatorFamily

universe uF uV

section Rescaling

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {ι : Type} [Fintype ι]
  {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
  (P : RationalFamily (T := T) (B := B) (B' := B') π π' θ θ')
  (b c : RegularFunction T ι) (hc : ∀ s, regularEval T c s ≠ 0)

/-- Multiply a rational presentation by `b / c`, with `c` everywhere nonzero
on the exponent parameter space. -/
private def rescalePresentation : RationalFamily (T := T) (B := B) (B' := B') π π' θ θ' where
  den := c * P.den
  den_ne_zero := by
    obtain ⟨s, hs⟩ := P.den_ne_zero
    exact ⟨s, mul_ne_zero (hc s) hs⟩
  chartNumerator χ := b.val χ • P.chartNumerator χ
  chartNumerator_polynomial := by
    let := T.topology
    exact P.chartNumerator_polynomial.regular_smul b
  num s := regularEval T b s • P.num s
  chart s f := by
    rw [Representation.IntertwiningMap.smul_apply, map_smul, P.chart]
    rfl

private theorem rescalePresentation_value (s : ι → ℂ) :
    (rescalePresentation P b c hc).value s =
      (regularEval T b s / regularEval T c s) • P.value s := by
  change (regularEval T c s * P.denAt s)⁻¹ • (regularEval T b s • P.num s) =
    (regularEval T b s / regularEval T c s) • ((P.denAt s)⁻¹ • P.num s)
  simp only [mul_inv_rev, div_eq_mul_inv, smul_smul]
  congr 1
  ring

end Rescaling

private def scaleIntertwiningEquiv {G : Type*} [Monoid G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (E : ρ.Equiv σ) (c : ℂ) (hc : c ≠ 0) : ρ.Equiv σ :=
  (c • E.toIntertwiningMap).ofBijective
    ((LinearEquiv.smulOfNeZero ℂ W c hc).bijective.comp E.bijective)

set_option maxHeartbeats 2500000 in
/-- Holomorphy and all regular values descend through the refinement of blocks. -/
theorem refinedIntertwiningAtPoint : RefinedIntertwiningAtPointStatement.{uF, uV} := by
  intro p hp F ψ ν N B π S δ v hπ hδ hiso σ s
  dsimp only
  intro hFine
  let T := F.canonicalTopologicalData
  let := T.topology
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let μ : Measure F.Carrier := ν.val.measure
  let : μ.IsAddHaarMeasure := ν.val.isAddHaar
  let D := B.flatten S
  let δD := Parabolic.flattenedSmoothFamily F T B S δ
  let τ := refinedPermutation B S σ
  let t := refinedParameter B S v
  change IsNormalizedHolomorphicAt.{uF, uV} F ψ ν τ δD (t s) at hFine
  let E := fun i => Classical.choice (hiso i)
  let sourceEquiv := fun q => refinementSourceEquiv T B S π δ v q E
  let targetEquiv := fun q => refinementTargetEquiv T B S σ π δ v q E
  obtain ⟨P', hP', hregP'⟩ := hFine
  have hValue' : IsNormalizedValue.{uF, uV} F ψ ν τ δD (t s) (P'.value (t s)) :=
    ⟨P', hP', hregP', rfl⟩
  obtain ⟨L', e', U', hf', hU', heq'⟩ := hP'
  have hregU' : ∃ q, U'.IsRegularAt (t q) :=
    exists_regular_refinedParameter_of_unnormalized T B S σ δ v U' (μ := μ) hU'
  let U := refinementPullback T B S σ π δ v E U' hregU'
  have hU : IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν σ π U :=
    isUnnormalizedPresentation_refinementPullback T B S σ π δ v E U' hregU'
      (μ := μ) hU' (fun i => (hπ i).2)
  let P := refinementPullback T B S σ π δ v E P' ⟨s, hregP'⟩
  obtain ⟨L, e, hf⟩ := inversionPairFactorsExistence.{uF, uV} p F ψ ν N B π hπ σ
  let coarseEpsilon := inversionEpsilonRegular T σ e
  let b := (B.flattenBlockEquiv S).symm
  let fineEpsilon := regularFunctionAffinePullback T (fun k : Fin D.length => (b k).1)
    (fun k => (v (b k).1 (b k).2 : ℂ)) (inversionEpsilonRegular T τ e')
  have hFineEpsilon (q : Fin B.length → ℂ) :
      regularEval T fineEpsilon q = regularEval T (inversionEpsilonRegular T τ e') (t q) :=
    regularEval_affinePullback T _ _ _ q
  have hFineEpsilon₀ (q : Fin B.length → ℂ) : regularEval T fineEpsilon q ≠ 0 := by
    rw [hFineEpsilon]
    exact regularEval_inversionEpsilonRegular_ne_zero T τ e' (t q)
  have hCoarseEpsilon₀ (q : Fin B.length → ℂ) : regularEval T coarseEpsilon q ≠ 0 :=
    regularEval_inversionEpsilonRegular_ne_zero T σ e q
  let Q := rescalePresentation P coarseEpsilon fineEpsilon hFineEpsilon₀
  have hN (q : Fin B.length → ℂ) :
      normalizingNumerator T σ L q = normalizingNumerator T τ L' (t q) :=
    refinement_eval_inversionProduct F ψ ν B S π δ v σ hπ hδ hiso L e L' e' hf hf' 1 q
  have hD (q : Fin B.length → ℂ) :
      regularEval T coarseEpsilon q * normalizingDenominator T τ L' e' (t q) =
        regularEval T fineEpsilon q * normalizingDenominator T σ L e q := by
    have hpoly := refinement_eval_inversionProduct F ψ ν B S π δ v σ hπ hδ hiso
      L e L' e' hf hf' 0 q
    simp only [zero_add] at hpoly
    rw [normalizingDenominator_eq_poly_mul_epsilon T τ,
      normalizingDenominator_eq_poly_mul_epsilon T σ, hpoly, ← hFineEpsilon q]
    change regularEval T coarseEpsilon q * (_ * regularEval T fineEpsilon q) =
      regularEval T fineEpsilon q * (_ * regularEval T coarseEpsilon q)
    ring
  have hcleared (q : Fin B.length → ℂ) :
      (normalizingNumerator T σ L q * U.denAt q) • P.num q =
        (P.denAt q * normalizingDenominator T τ L' e' (t q)) • U.num q := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change ((normalizingNumerator T σ L q * U.denAt q) • P.num q) f =
      ((P.denAt q * normalizingDenominator T τ L' e' (t q)) • U.num q) f
    simp only [Representation.IntertwiningMap.smul_apply, hN, U, P,
      refinementPullback_denAt, refinementPullback_num_apply]
    have h := DFunLike.congr_fun (heq' (t q)) (sourceEquiv q f)
    simp only [Representation.IntertwiningMap.smul_apply] at h
    simpa only [map_smul] using congrArg (fun y => (targetEquiv q).symm y) h
  have hQ : IsNormalizedPresentation.{uF, uV} F ψ ν σ π Q := by
    refine ⟨L, e, U, hf, hU, fun q => ?_⟩
    change (normalizingNumerator T σ L q * U.denAt q) •
        (regularEval T coarseEpsilon q • P.num q) =
      ((regularEval T fineEpsilon q * P.denAt q) * normalizingDenominator T σ L e q) • U.num q
    calc
      _ = regularEval T coarseEpsilon q •
          ((normalizingNumerator T σ L q * U.denAt q) • P.num q) := by
            rw [smul_smul, smul_smul, mul_comm]
      _ = regularEval T coarseEpsilon q •
          ((P.denAt q * normalizingDenominator T τ L' e' (t q)) • U.num q) := by
            rw [hcleared q]
      _ = _ := by
        rw [smul_smul, mul_left_comm (regularEval T coarseEpsilon q), hD]
        congr 1
        ring
  have hregQ : Q.IsRegularAt s := by
    change regularEval T fineEpsilon s * P.denAt s ≠ 0
    apply mul_ne_zero (hFineEpsilon₀ s)
    dsimp only [P]
    rwa [refinementPullback_denAt]
  refine ⟨⟨Q, hQ, hregQ⟩, ?_⟩
  intro A A' hA hA'
  have hValue : IsNormalizedValue.{uF, uV} F ψ ν σ π s (Q.value s) :=
    ⟨Q, hQ, hregQ, rfl⟩
  rw [hA.unique hValue, hA'.unique hValue']
  let c := regularEval T fineEpsilon s / regularEval T coarseEpsilon s
  refine ⟨sourceEquiv s, scaleIntertwiningEquiv (targetEquiv s) c
    (div_ne_zero (hFineEpsilon₀ s) (hCoarseEpsilon₀ s)), fun f => ?_⟩
  change P'.value (t s) (sourceEquiv s f) = c • targetEquiv s (Q.value s f)
  have hQvalue : Q.value s f =
      (regularEval T coarseEpsilon s / regularEval T fineEpsilon s) •
        (targetEquiv s).symm (P'.value (t s) (sourceEquiv s f)) := by
    dsimp only [Q, P]
    rw [rescalePresentation_value, Representation.IntertwiningMap.smul_apply,
      refinementPullback_value_apply]
  rw [hQvalue, map_smul, Representation.Equiv.apply_symm_apply, smul_smul]
  have hc : c * (regularEval T coarseEpsilon s / regularEval T fineEpsilon s) = 1 := by
    dsimp only [c]
    rw [div_mul_div_comm, mul_comm (regularEval T fineEpsilon s),
      div_self (mul_ne_zero (hCoarseEpsilon₀ s) (hFineEpsilon₀ s))]
  rw [hc, one_smul]

end Langlands.NormalizedIntertwining
