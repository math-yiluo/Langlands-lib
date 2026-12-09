import Langlands.Representation.NormalizedIntertwining.CocycleLeviContinuation
import Langlands.Representation.NormalizedIntertwining.Normalized

/-! # The p-adic normalization identity in Shahidi's flat model -/

noncomputable section

open scoped NNReal Polynomial

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T₀" => F.canonicalTopologicalData
local instance : TopologicalSpace F.Carrier := (T₀).topology
local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
local instance : IsTopologicalRing F.Carrier := isTopologicalRing T₀
local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
local instance : MeasurableSpace F.Carrier := borel F.Carrier
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance (r : ℕ) : NonarchimedeanGroup (GeneralLinear r F.Carrier) :=
  (T₀).generalLinearNonarchimedean r

variable {m n : ℕ}
  (π₀ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (π₁ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "B₀" => Shahidi.twoBlocks (m + 1) (n + 1) hm hn
local notation "π" => Classification.twoBlockFactors hm hn π₀ π₁
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "B'" => permutedShape B₀ τ
local notation "π'" => permutedBlocks (T := T₀) (B := B₀) τ π
local notation "b" => balancedTwoBlockParameter
local notation "W" => PiTensorProduct ℂ (Shahidi.pairCarrier π₁ π₀)

/-- Read the value at `g` of a normalized target section in Shahidi's swapped tensor order. -/
def balancedShahidiTargetEvaluation (z : ℂ) (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    induced T₀ B' π' (permutedParameter (B := B₀) τ (b z)) →ₗ[ℂ] W :=
  (LinearMap.proj g).comp
    (((T₀).shahidiTargetFunction hm hn z π₀.representation π₁.representation).comp
      (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ z).toLinearEquiv.toLinearMap)

private theorem balancedShahidiTargetEvaluation_apply (z : ℂ)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier)
    (v : induced T₀ B' π' (permutedParameter (B := B₀) τ (b z))) :
    balancedShahidiTargetEvaluation π₀ π₁ z g v =
      (T₀).shahidiTargetEval hm hn z π₀.representation π₁.representation
        (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ z v) g := rfl

private theorem rectangularShahidiModulus (ν : AdditiveHaarMeasure F.Carrier) :
    Shahidi.IsModulusScaling hm hn (T₀).shahidiAbsoluteValue
      (rectangularMeasure ν (n + 1) (m + 1)) := by
  have : SigmaFinite ν.measure := inferInstance
  exact (T₀).isModulusScaling_padic hm hn _

set_option maxHeartbeats 1500000 in
/-- The cleared comparison on a uniform right half-plane, and entire evaluations of the
normalized numerator and denominator on the balanced parameter line. -/
def ShahidiFlatNormalizedComparisonStatement : Prop :=
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (ω : Fin 2 → (F.Carrierˣ →* ℂˣ))
    (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (P₀ P : RationalFamily π π' id (permutedParameter (B := B₀) τ)),
    (∀ i, Classification.HasScalarCharacter (π i).representation GeneralLinear.scalar (ω i)) →
    IsInversionPairFactors.{uF, uV} F ψ ν τ π L e →
    IsSelfDualUnnormalizedPresentation.{uF, uV} F ψ ν τ π P₀ →
    (∀ s : Fin 2 → ℂ,
      (normalizingNumerator T₀ τ L s * P₀.denAt s) • P.num s =
        (P.denAt s * normalizingDenominator T₀ τ L e s) • P₀.num s) →
    let c : ℂ := ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹
    let μ := rectangularMeasure ν.val (n + 1) (m + 1)
    c ≠ 0 ∧
      (∃ a : ℝ, ∀ z : ℂ, a < z.re →
        ∀ f : (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation,
          ∃ hf : f ∈ (T₀).shahidiSourceDomain hm hn z π₀.representation π₁.representation μ,
            ∀ g : GeneralLinear (m + 1 + (n + 1)) F.Carrier,
              (normalizingDenominator T₀ τ L e (b z) * P.denAt (b z)) •
                  (T₀).shahidiTargetEval hm hn z π₀.representation π₁.representation
                    ((T₀).shahidiIntertwining hm hn z π₀.representation π₁.representation
                      (rectangularShahidiModulus (m := m) (n := n) ν.val)
                      π₀.isSmooth π₁.isSmooth ⟨f, hf⟩) g =
                (c * normalizingNumerator T₀ τ L (b z)) •
                  balancedShahidiTargetEvaluation π₀ π₁ z g
                    (P.num (b z) ((balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm f))) ∧
      Differentiable ℂ (fun z : ℂ => P.denAt (b z)) ∧
      ∀ f : ∀ z : ℂ, (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation,
        IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f →
        ∀ g : GeneralLinear (m + 1 + (n + 1)) F.Carrier,
          ∃ (d : ℕ) (w : Fin d → W) (h : Fin d → ℂ → ℂ),
            (∀ i, Differentiable ℂ (h i)) ∧ ∀ z : ℂ,
              balancedShahidiTargetEvaluation π₀ π₁ z g
                (P.num (b z) ((balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm (f z))) =
                ∑ i, h i z • w i

private theorem differentiable_balancedParameter : Differentiable ℂ b := by
  have hb : b = fun z => balancedTwoBlockParameterCLM (fun _ => z) := by
    funext z
    rw [balancedTwoBlockParameterCLM_apply]
  rw [hb]
  exact balancedTwoBlockParameterCLM.differentiable.comp
    (differentiable_pi.mpr fun _ => differentiable_id)

set_option maxHeartbeats 2500000 in
private theorem compactRestriction_of_shahidiFlat
    (f : ∀ z : ℂ, (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation)
    (hf : IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f) (z : ℂ) :
    compactRestriction ((balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm (f z)) =
      compactRestriction ((balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ 0).symm (f 0)) := by
  funext k
  let v := (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm (f z)
  let v₀ := (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ 0).symm (f 0)
  apply (balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z).injective
  change balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z
      (inducedEval v k.val) =
    balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z (inducedEval v₀ k.val)
  have hTensor : balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ z (inducedEval v₀ k.val) =
      balancedShahidiSourceTensorEquiv T₀ hm hn π₀ π₁ 0 (inducedEval v₀ k.val) := by
    apply Shahidi.pairFlip.injective
    simp only [← balancedShahidiTargetTensorEquiv_reindex]
    exact balancedShahidiTargetTensorEquiv_apply_eq π₀ π₁ z 0 _
  have hz := balancedShahidiSourceEquiv_eval T₀ hm hn π₀ π₁ z v k.val
  have h₀ := balancedShahidiSourceEquiv_eval T₀ hm hn π₀ π₁ 0 v₀ k.val
  simp only [v, Representation.Equiv.apply_symm_apply] at hz
  simp only [v₀, Representation.Equiv.apply_symm_apply] at h₀
  exact hz.symm.trans ((hf z k).trans (h₀.trans hTensor.symm))

private theorem differentiable_balancedTwist (q : (B').parabolic F.Carrier) :
    Differentiable ℂ (fun z : ℂ =>
      (parabolicTwist T₀ B' (permutedParameter (B := B₀) τ (b z)) q : ℂ)) := by
  change Differentiable ℂ (fun z : ℂ =>
    ((∏ i : Fin (B').length, (T₀).determinantComplexPower ((B').size i)
      ((permutedParameter (B := B₀) τ (b z)) i) ((B').leviProjection F.Carrier q i) : ℂˣ) : ℂ))
  simp only [Units.coe_prod, (T₀).determinantComplexPower_apply]
  apply Differentiable.fun_finsetProd
  intro i _
  exact ((differentiable_apply (τ⁻¹ i)).comp differentiable_balancedParameter).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (Units.ne_zero _))))

set_option maxHeartbeats 2200000 in
private theorem shahidiFlatNumerator_entire
    (P : RationalFamily π π' id (permutedParameter (B := B₀) τ))
    (f : ∀ z : ℂ, (T₀).ShahidiSourceSpace hm hn z π₀.representation π₁.representation)
    (hf : IsFlatShahidiSourceFamily m n π₀.representation π₁.representation f)
    (g : GeneralLinear (m + 1 + (n + 1)) F.Carrier) :
    ∃ (d : ℕ) (w : Fin d → W) (h : Fin d → ℂ → ℂ),
      (∀ i, Differentiable ℂ (h i)) ∧ ∀ z : ℂ,
        balancedShahidiTargetEvaluation π₀ π₁ z g
          (P.num (b z) ((balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm (f z))) =
          ∑ i, h i z • w i := by
  let f' (z : ℂ) := (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm (f z)
  obtain ⟨d, h, v, hh, hv⟩ := P.isEntireFamily_chartNumerator (compactRestriction (f' 0))
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T₀ B' g
  let q' : (B').parabolic F.Carrier := ⟨q, hq⟩
  let χ (z : ℂ) : ℂ := parabolicTwist T₀ B' (permutedParameter (B := B₀) τ (b z)) q'
  let E : CompactChart T₀ B' π' →ₗ[ℂ] W :=
    ((balancedShahidiTargetTensorEquiv T₀ hm hn π₀ π₁ 0).toLinearMap.comp
      (inducingAction π' 0 q')).comp (LinearMap.proj ⟨k, hk⟩)
  refine ⟨d, fun i => E (v i), fun i z => χ z * h i (b z), ?_, fun z => ?_⟩
  · intro i
    have hd : Differentiable ℂ (h i) := fun s => (hh i s (Set.mem_univ _)).differentiableAt
    exact (differentiable_balancedTwist q').mul (hd.comp differentiable_balancedParameter)
  · let u := P.num (b z) (f' z)
    have hu : compactRestriction u = ∑ i, h i (b z) • v i := by
      refine (P.chart (b z) (f' z)).trans ?_
      rw [compactRestriction_of_shahidiFlat π₀ π₁ f hf z]
      exact hv (b z)
    have he : balancedShahidiTargetEvaluation π₀ π₁ z (q * k) u =
        χ z • E (compactRestriction u) := by
      change (T₀).shahidiTargetEval hm hn z π₀.representation π₁.representation
          (balancedShahidiTargetEquiv T₀ hm hn π₀ π₁ z u) (q'.val * k) = _
      rw [balancedShahidiTargetEquiv_eval, balancedShahidiTargetTensorEquiv_apply_eq π₀ π₁ z 0,
        inducedEval_parabolic_mul, inducingAction_eq 0 (permutedParameter (B := B₀) τ (b z))]
      simp only [Pi.zero_apply, sub_zero, LinearMap.smul_apply, map_smul]
      rfl
    change balancedShahidiTargetEvaluation π₀ π₁ z (q * k) u = _
    rw [he, hu, map_sum, Finset.smul_sum]
    simp only [map_smul, smul_smul]

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 2048 in
/-- The local block swap is the cleared Rankin–Selberg normalization in Shahidi's model,
and the numerator has entire finite-dimensional evaluations on flat sections. -/
theorem shahidiFlatNormalizedComparison :
    ShahidiFlatNormalizedComparisonStatement π₀ π₁ := by
  intro ψ ν ω L e P₀ P hω _ hU hclear
  dsimp only
  let c : ℂ := ((ω 0 (-1) : ℂ) ^ (n + 1))⁻¹
  let μ := rectangularMeasure ν.val (n + 1) (m + 1)
  have hν : SigmaFinite ν.val.measure := inferInstance
  refine ⟨inv_ne_zero (pow_ne_zero _ (Units.ne_zero _)), ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hU
    refine ⟨a, fun z hz f => ?_⟩
    have hs : ∀ ij ∈ permutationInversions (B₀).length τ, a < (b z ij.1 - b z ij.2).re := by
      rw [permutationInversions_swap_adjacent (i := (0 : Fin 2)) (j := 1) rfl]
      intro ij hij
      rw [Finset.mem_singleton] at hij
      subst ij
      rwa [balancedTwoBlockParameter_sub]
    obtain ⟨hreg, hint⟩ := ha (b z) hs
    let f' := (balancedShahidiSourceEquiv T₀ hm hn π₀ π₁ z).symm f
    have hbridge := signedIntertwiningIntegral_to_shahidi hm hn π₀ π₁ ν.val hν hω z hint f'
    simp only [f', Representation.Equiv.apply_symm_apply] at hbridge
    have hf : f ∈ (T₀).shahidiSourceDomain hm hn z π₀.representation π₁.representation μ :=
      (Shahidi.mem_convergenceDomain hm hn π₀.representation π₁.representation μ f).mpr
        (Shahidi.mem_intertwiningDomain.mpr ⟨_, hbridge⟩)
    refine ⟨hf, fun g => ?_⟩
    let := (T₀).leviTopologicalGroup B₀
    let hμ := rectangularShahidiModulus (m := m) (n := n) ν.val
    have hvalue : (T₀).shahidiTargetEval hm hn z π₀.representation π₁.representation
        ((T₀).shahidiIntertwining hm hn z π₀.representation π₁.representation hμ
          π₀.isSmooth π₁.isSmooth ⟨f, hf⟩) g =
        c • balancedShahidiTargetEvaluation π₀ π₁ z g (P₀.value (b z) f') := by
      apply Shahidi.pairFlip.symm.injective
      rw [map_smul, balancedShahidiTargetEvaluation_apply]
      have hShahidi := (T₀).hasIntegral_shahidiIntertwining hm hn z hμ
        π₀.isSmooth π₁.isSmooth ⟨f, hf⟩ g
      exact SmoothWeakIntegral.HasIntegral.unique ((T₀).leviCompactOpenCofinal B₀)
        (Shahidi.isSmooth_pairRepresentation hm hn π₀.isSmooth π₁.isSmooth)
        hShahidi (hbridge g)
    let rnum := normalizingNumerator T₀ τ L (b z)
    let rden := normalizingDenominator T₀ τ L e (b z)
    have hreg' : P₀.denAt (b z) ≠ 0 := hreg
    have hden : P₀.denAt (b z) • P₀.value (b z) = P₀.num (b z) := by
      simp only [RationalFamily.value, smul_smul, mul_inv_cancel₀ hreg', one_smul]
    have hnum : (rden * P.denAt (b z)) • P₀.value (b z) = rnum • P.num (b z) := by
      apply smul_right_injective _ hreg'
      change P₀.denAt (b z) • ((rden * P.denAt (b z)) • P₀.value (b z)) =
        P₀.denAt (b z) • (rnum • P.num (b z))
      rw [smul_comm (P₀.denAt (b z)) (rden * P.denAt (b z)), hden]
      simpa only [smul_smul, mul_comm rden (P.denAt (b z)), mul_comm (P₀.denAt (b z)) rnum] using
        (hclear (b z)).symm
    have he := congrArg (fun A : InducedMap T₀ B₀ π (b z) π' (permutedParameter τ (b z)) =>
      balancedShahidiTargetEvaluation π₀ π₁ z g (A f')) hnum
    simp only [Representation.IntertwiningMap.smul_apply, map_smul] at he
    rw [hvalue, smul_comm (rden * P.denAt (b z)) c, he, smul_smul]
  · have hd : Differentiable ℂ (regularEval T₀ P.den) :=
      fun s => (isEntire_regularEval T₀ P.den s (Set.mem_univ _)).differentiableAt
    exact hd.comp differentiable_balancedParameter
  · exact shahidiFlatNumerator_entire π₀ π₁ P

end Langlands.NormalizedIntertwining
