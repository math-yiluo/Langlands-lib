import Langlands.Endoscopy.SU21.Normalization
import Langlands.Endoscopy.SU21.InductionProof
import Langlands.Endoscopy.SU21.NormSignProof
import Langlands.Endoscopy.SU21.CoefficientProof
import Langlands.Endoscopy.SU21.QuadraticConstantProof
import Langlands.Endoscopy.SU21.TestEvaluationProof
import Langlands.Endoscopy.SL2Unramified
import Langlands.Endoscopy.GenericIntertwining.ConjugateLambda
import Langlands.LocalFactor.CommonClosureCoherence

/-! # The nonsplit local coefficient under restriction of scalars: proof -/

noncomputable section

open Filter Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.NonabelianSystem Langlands.HarmonicAnalysis
open scoped Topology

namespace Langlands.Endoscopy.SU21

universe u

namespace NormalizationProof

/-- A germ equation `L⁻¹ W C = C` near a point of the strip, where `C` does not vanish,
forces `L = W`. -/
theorem eq_of_eventuallyEq {C : ℂ → ℂ} {L W : ℂ}
    (hC : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → C s ≠ 0)
    (hD : (fun s => L⁻¹ * (W * C s)) =ᶠ[𝓝[≠] (1 / 4 : ℂ)] C) : L = W := by
  have hS : ∀ᶠ s in 𝓝[≠] (1 / 4 : ℂ), 0 < s.re ∧ s.re < 1 / 2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    apply IsOpen.mem_nhds
    · exact (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    · constructor <;> norm_num
  obtain ⟨s, hs, hre⟩ := (Filter.Eventually.and hD hS).exists
  have hCs := hC s hre.1 hre.2
  have h1 : L⁻¹ * W = 1 := by
    apply mul_right_cancel₀ hCs
    rw [one_mul, mul_assoc]
    exact hs
  have hL : L ≠ 0 := by
    rintro rfl
    rw [inv_zero, zero_mul] at h1
    exact zero_ne_one h1
  rw [inv_mul_eq_one₀ hL] at h1
  exact h1

/-- The scalar bookkeeping for the opposite character. -/
theorem neg_algebra {q γE γF k x n : ℂ} (hn : n ≠ 0) (hkx : k * x = 1) :
    (n * q)⁻¹ * (k * γE) * (x * n * γF) = q⁻¹ * γE * γF := by
  rw [mul_inv]
  calc _ = (k * x) * (n⁻¹ * n) * (q⁻¹ * γE * γF) := by ring
    _ = _ := by rw [hkx, inv_mul_cancel₀ hn]; ring

/-- The ratio of the two Weyl constants once both quadratic constants change sign. -/
theorem ratio_algebra {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ^ 2 = 1)
    (hd : d ^ 2 = 1) :
    (c * a * (d * b) ^ 2) ^ 2 / (d * b) / ((a * b ^ 2) ^ 2 / b) = d := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    norm_num at hd
  have h1 : (c * a * (d * b) ^ 2) ^ 2 = (a * b ^ 2) ^ 2 := by
    calc _ = c ^ 2 * (d ^ 2) ^ 2 * (a * b ^ 2) ^ 2 := by ring
      _ = _ := by rw [hc, hd]; ring
  rw [h1]
  field_simp
  linear_combination (-1 : ℂ) * hd

section Scale

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

theorem normalizedAbsUnits_neg_one :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    (T.normalizedAbsUnits (-1) : NNReal) = 1 := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have hord : T.ord ((-1 : F.Carrierˣ) : F.Carrier) = 0 := by
    have h := T.ord_mul (x := ((-1 : F.Carrierˣ) : F.Carrier))
      (y := ((-1 : F.Carrierˣ) : F.Carrier)) (Units.ne_zero _) (Units.ne_zero _)
    rw [← Units.val_mul, neg_one_mul, neg_neg, Units.val_one, T.ord_one] at h
    omega
  apply NNReal.eq
  rw [T.normalizedAbsUnits_coe, T.normalizedAbs_of_ne_zero (Units.ne_zero _), hord,
    neg_zero, zpow_zero, NNReal.coe_one]

/-- Scaling by `-1` does not change the Haar measure attached to the scaled character. -/
theorem scaledHaar_neg_one
    (μ : @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)) :
    TateRecovery.scaledHaar T μ (-1) = μ := by
  let := T.topology
  let := borel F.Carrier
  apply AdditiveHaarMeasure.ext
  rw [TateRecovery.scaledHaar_measure, normalizedAbsUnits_neg_one, NNReal.sqrt_one, one_smul]

/-- The Tate gamma expression for `x ↦ ψ(-x)` with the same measure. -/
theorem tateGamma_neg_one :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := borel F.Carrier
    ∀ (χ : Quasicharacter F.Carrier) (ψ : UnitaryAdditiveCharacter F.Carrier)
      (μ : AdditiveHaarMeasure F.Carrier) (s : ℂ),
      TateRecovery.tateGamma T χ (ψ.scale (-1)) μ s =
        (χ (-1) : ℂ) * TateRecovery.tateGamma T χ ψ μ s := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  intro χ ψ μ s
  have h := TateRecovery.tateGamma_scale T χ ψ μ (-1) s
  rw [scaledHaar_neg_one, TestEvaluationProof.absPower_neg_one, mul_one] at h
  exact h

end Scale

end NormalizationProof

open NormalizationProof in
/-- The normalization of the nonsplit coefficient under restriction of scalars, assuming
the identification of the quadratic induction constant. -/
theorem normalization_of {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)
    (hQ : QuadraticConstantStatement K) : NormalizationStatement K := by
  intro e ε hε A F E i h
  let : Algebra (Padic p) F.field := (F.asPadicField (p := p)).algebra
  let : Algebra (Padic p) E.field := (E.asPadicField (p := p)).algebra
  let : Algebra F.field E.field := (IntermediateField.inclusion h).toAlgebra
  let : IsScalarTower (Padic p) F.field E.field := IsScalarTower.of_algebraMap_eq' rfl
  let := (fieldData K A).topology
  let := (fieldData K A).valuativeRel
  let := (fieldData K A).localField
  let := (fieldData K F).topology
  let := (fieldData K F).valuativeRel
  let := (fieldData K F).localField
  let := (fieldData K E).topology
  let := (fieldData K E).valuativeRel
  let := (fieldData K E).localField
  intro c₀
  let : CharZero F.field := c₀ (F.asPadicField (p := p))
  let : CharZero E.field := c₀ (E.asPadicField (p := p))
  let : IsModuleTopology F.field E.field :=
    PadicField.padicTowerModuleTopology p (F.asPadicField (p := p)) (E.asPadicField (p := p))
  let := LocalFieldTopology.totallyDisconnectedSpace F.field
  let := LocalFieldTopology.totallyDisconnectedSpace E.field
  let := borel F.field
  let := borel E.field
  have : BorelSpace F.field := ⟨rfl⟩
  have : BorelSpace E.field := ⟨rfl⟩
  intro _ ψ da dx dy dz ψF ψE hda hdx hdy hdz χ μ η hχ hμ hη ξ κ C W P ψ' holds
  -- The coefficient over `E/F` and its nonvanishing on the strip.
  have hCoef := coefficientStatement (F.asPadicField (p := p)) (E.asPadicField (p := p))
    (fieldData K F) (fieldData K E) ψF dx dy dz hdx hdy hdz χ μ η hχ hμ hη
  have hStrip : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → C s ≠ 0 := fun s h1 h2 =>
    (coefficientStrip (F.asPadicField (p := p)) (E.asPadicField (p := p))
      (fieldData K F) (fieldData K E) ψF dx dy dz hdx hdy hdz χ μ η hχ hμ hη s h1 h2).1
  -- Induction and the tower law, for an arbitrary additive character of `A`.
  have hInd := (inductionStatement K).2 e ε hε
  have hfin : Module.finrank F.field E.field = 2 :=
    Algebra.IsQuadraticExtension.finrank_eq_two _ _
  have hgen : ∀ φ : AdditiveCharacter K A,
      towerLambda K e ε F E h (traceCharacter K A F i φ) dx dz ≠ 0 ∧
      towerLambda K e ε A F i φ da dx ≠ 0 ∧
      W φ = (towerLambda K e ε F E h (traceCharacter K A F i φ) dx dz *
          towerLambda K e ε A F i φ da dx ^ 2) ^ 2 / towerLambda K e ε A F i φ da dx ∧
      ∀ s, (W φ)⁻¹ * P φ s =
        (towerLambda K e ε F E h (traceCharacter K A F i φ) dx dz)⁻¹ *
          TateRecovery.tateGamma (fieldData K E) κ
            (traceCharacter K F E h (traceCharacter K A F i φ)) dz s *
          TateRecovery.tateGamma (fieldData K F) (ξ * η) (traceCharacter K A F i φ) dx (2 * s) := by
    intro φ
    obtain ⟨ha, -, -⟩ := hInd F E h (traceCharacter K A F i φ) dx dz
    obtain ⟨hb, hγF, htow⟩ := hInd A F i φ da dx
    obtain ⟨-, hγE, -⟩ := hInd A E (i.trans h) φ da dz
    have hT : towerLambda K e ε A E (i.trans h) φ da dz =
        towerLambda K e ε F E h (traceCharacter K A F i φ) dx dz *
          towerLambda K e ε A F i φ da dx ^ 2 := by
      rw [← hfin]
      exact htow E h dz
    have hW : W φ = (towerLambda K e ε F E h (traceCharacter K A F i φ) dx dz *
          towerLambda K e ε A F i φ da dx ^ 2) ^ 2 / towerLambda K e ε A F i φ da dx := by
      show towerLambda K e ε A E (i.trans h) φ da dz ^ 2 / towerLambda K e ε A F i φ da dx = _
      rw [hT]
    refine ⟨ha, hb, hW, fun s => ?_⟩
    have hP : P φ s = towerLambda K e ε A E (i.trans h) φ da dz *
          TateRecovery.tateGamma (fieldData K E) κ (traceCharacter K A E (i.trans h) φ) dz s *
        (towerLambda K e ε A F i φ da dx *
          TateRecovery.tateGamma (fieldData K F) (ξ * η) (traceCharacter K A F i φ) dx
            (2 * s)) := by
      show inducedGamma K e ε A E (i.trans h) φ da κ s *
        inducedGamma K e ε A F i φ da (ξ * η) (2 * s) = _
      rw [hγE, hγF]
    rw [hW, hP, hT, traceCharacter_trans K A F E i h φ]
    field_simp
  -- The character `x ↦ ψ(-x)` and its trace pullbacks, with the same self-dual measures.
  have hψ'F : traceCharacter K A F i ψ' = ψF.scale (-1) :=
    GenericIntertwining.trace_oppositeCharacter K A F i ψ
  have htrF : traceCharacter K F E h (ψF.scale (-1)) = ψE.scale (-1) :=
    GenericIntertwining.trace_oppositeCharacter K F E h ψF
  let := LocalFieldTopology.totallyDisconnectedSpace A.field
  let := borel A.field
  have : BorelSpace A.field := ⟨rfl⟩
  have hda' : SelfDualOn K A ψ' da := GenericIntertwining.selfDual_neg hda
  have hdx' : SelfDualOn K F (ψF.scale (-1)) dx := GenericIntertwining.selfDual_neg hdx
  have hdz' : SelfDualOn K E (ψE.scale (-1)) dz := GenericIntertwining.selfDual_neg hdz
  have hdxψ' : SelfDualOn K F (traceCharacter K A F i ψ') dx := by
    rw [hψ'F]
    exact hdx'
  have hdzψ' : SelfDualOn K E (traceCharacter K F E h (ψF.scale (-1))) dz := by
    rw [htrF]
    exact hdz'
  -- The quadratic constants of `E/F` for both signs.
  have hQEF := (hQ e ε hε F E h η hη).2
  have hlam : towerLambda K e ε F E h (traceCharacter K A F i ψ) dx dz =
      quadraticLambda (fieldData K F) η ψF dx := hQEF ψF dx dz hdx hdz
  have hspec := quadraticLambda_spec (fieldData K F) η hη.2.1 ψF dx hdx
  have hlam' : towerLambda K e ε F E h (traceCharacter K A F i ψ') dx dz =
      (η (-1) : ℂ) * quadraticLambda (fieldData K F) η ψF dx := by
    rw [hψ'F, hQEF _ dx dz hdx' hdzψ']
    exact hspec.2.2
  -- `κ(-1) ξ(-1) = 1`.
  have hneg : Units.map (algebraMap F.field E.field).toMonoidHom (-1 : F.fieldˣ) =
      (-1 : E.fieldˣ) := by
    ext
    simp
  have hκξ : (κ (-1) : ℂ) * (ξ (-1) : ℂ) = 1 := by
    have h1 : κ (-1) = ξ (-1) := by
      rw [← hneg]
      change restrictChar F.field (inducingChar χ μ) (-1) = restrictChar F.field χ (-1)
      rw [TestEvaluationProof.restrictChar_inducingChar]
    rw [h1, ← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one]
  -- The two consistent signs.
  have hW : ∀ φ, W φ ≠ 0 := by
    intro φ
    obtain ⟨ha, hb, hWφ, -⟩ := hgen φ
    rw [hWφ]
    exact div_ne_zero (pow_ne_zero _ (mul_ne_zero ha (pow_ne_zero _ hb))) hb
  have hCψ : ∀ s, (W ψ)⁻¹ * P ψ s = C s := by
    intro s
    rw [(hgen ψ).2.2.2 s, hlam]
    rfl
  have hCψ' : ∀ s, (W ψ')⁻¹ * P ψ' s = C s := by
    intro s
    rw [(hgen ψ').2.2.2 s, hlam', hψ'F, htrF, tateGamma_neg_one, tateGamma_neg_one]
    have hmul : (((ξ * η) (-1) : ℂˣ) : ℂ) = (ξ (-1) : ℂ) * (η (-1) : ℂ) := by
      rw [ContinuousMonoidHom.mul_apply, Units.val_mul]
    rw [hmul]
    exact neg_algebra (Units.ne_zero _) hκξ
  -- Uniqueness of the scalar.
  have huniq : ∀ φ, W φ ≠ 0 → (∀ s, (W φ)⁻¹ * P φ s = C s) →
      ∀ L : ℂ, holds (fun s => L⁻¹ * P φ s) ↔ L = W φ := by
    intro φ hWφ hWP L
    have hP : ∀ s, P φ s = W φ * C s := fun s => by
      rw [← hWP s, mul_inv_cancel_left₀ hWφ]
    constructor
    · intro hL
      apply eq_of_eventuallyEq hStrip
      have hgerm := hCoef.2 _ hL (1 / 4)
      have hfun : (fun s => L⁻¹ * P φ s) = fun s => L⁻¹ * (W φ * C s) :=
        funext fun s => by rw [hP s]
      rw [hfun] at hgerm
      exact hgerm
    · rintro rfl
      have hfun : (fun s => (W φ)⁻¹ * P φ s) = C := funext hWP
      rw [hfun]
      exact hCoef.1
  refine ⟨hCoef.1, ?_, ?_, ?_⟩
  · intro φ hφ
    rcases hφ with rfl | rfl
    · exact ⟨hW _, hCψ, huniq _ (hW _) hCψ⟩
    · exact ⟨hW _, hCψ', huniq _ (hW _) hCψ'⟩
  · intro s
    have hP' : P ψ' s = W ψ' * C s := by
      rw [← hCψ' s, mul_inv_cancel_left₀ (hW ψ')]
    rw [hP', div_eq_mul_inv]
    ring
  · intro _ ν hν
    have hQAF := (hQ e ε hε A F i ν hν).2
    have hlamA : towerLambda K e ε A F i ψ da dx = quadraticLambda (fieldData K A) ν ψ da :=
      hQAF ψ da dx hda hdx
    have hspecA := quadraticLambda_spec (fieldData K A) ν hν.2.1 ψ da hda
    have hlamA' : towerLambda K e ε A F i ψ' da dx =
        (ν (-1) : ℂ) * quadraticLambda (fieldData K A) ν ψ da := by
      rw [hQAF ψ' da dx hda' hdxψ']
      exact hspecA.2.2
    have hc : ((η (-1) : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hη.2.1, Units.val_one]
    have hd : ((ν (-1) : ℂˣ) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hν.2.1, Units.val_one]
    rw [(hgen ψ').2.2.1, (hgen ψ).2.2.1, hlam', hlamA', hlam, hlamA]
    exact ratio_algebra hspec.1 hspecA.1 hc hd

/-- The normalization of the nonsplit coefficient under restriction of scalars
(AGIKMS §2.7). -/
theorem normalization {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) :
    NormalizationStatement K :=
  normalization_of K (quadraticConstant K)

end Langlands.Endoscopy.SU21
