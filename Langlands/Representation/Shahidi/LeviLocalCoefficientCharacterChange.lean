import Langlands.Representation.Shahidi.LeviLocalCoefficientPadic
import Langlands.Representation.Shahidi.LeviJacquetCharacterChange

/-! # Change of additive character for Shahidi's local coefficient -/

noncomputable section

namespace Langlands.Shahidi.LocalCoefficientCharacterChange

open GeneralLinear Whittaker HarmonicAnalysis MeasureTheory RankinSelberg
open scoped NNReal TensorProduct

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "td" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (td).topology
private local instance : ValuativeRel F.Carrier := (td).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (td).localField
private local instance : SecondCountableTopology F.Carrier := (td).secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)
  (ω₁ ω₂ : F.Carrierˣ →* ℂˣ)
  (ψ : UnitaryAdditiveCharacter F.Carrier) (a : F.Carrierˣ)

local notation "hm" => Nat.add_one_pos m
local notation "hn" => Nat.add_one_pos n
local notation "d" => characterChangeElement a (m + 1 + n)

variable (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)

open LocalFactor

/-- The factor on the coefficient under a change of additive character with
all three measures fixed. -/
def fixedMeasureMonomial (m n : ℕ) (ω₁ ω₂ : F.Carrierˣ →* ℂˣ) (a : F.Carrierˣ) :
    RationalFunctions :=
  rationalEpsilonMonomial (ω₁ a ^ (n + 1) * (ω₂ a ^ (m + 1))⁻¹)
    (((m + 1) * (n + 1) : ℕ) * (td).ord (a : F.Carrier))

variable (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
  (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
  [μ.IsAddHaarMeasure] [μJ.IsAddHaarMeasure] [μJ'.IsAddHaarMeasure]

set_option maxHeartbeats 800000 in
private theorem localCoefficientFor_change
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier (m + 1) π₁ ω₁)
    (hω₂ : Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω₂)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) {C : RatFunc ℂ}
    (h : (td).IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μJ μJ' ℓ₁.val ℓ₂.val C) :
    (td).IsLeviShahidiLocalCoefficientFor π₁ π₂ (ψ.scale a) μ μJ μJ'
      (characterChangeFunctional ψ π₁ a ℓ₁).val (characterChangeFunctional ψ π₂ a ℓ₂).val
      (fixedMeasureMonomial F m n ω₁ ω₂ a * C) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun s hs => ?_⟩
  obtain ⟨hden, hwitness, hAt⟩ := hr s hs
  let x := spectralPoint (td).residueCardinality s
  let central := ω₁ a ^ (n + 1) * (ω₂ a ^ (m + 1))⁻¹
  let exponent : ℤ := ((m + 1) * (n + 1) : ℕ) * (td).ord (a : F.Carrier)
  have hx : x ≠ 0 := spectralPoint_ne_zero_of_pos (Nat.zero_lt_of_lt (td).residueCardinality_gt_one) s
  have hmonomial := regular_rationalEpsilonMonomial central exponent hx
  have hweight₁ : jacquetWeight td a m n s * (((ω₂ a : ℂˣ) : ℂ) ^ (m + 1))⁻¹ ≠ 0 :=
    mul_ne_zero (jacquetWeight_ne_zero td a m n s) (inv_ne_zero (pow_ne_zero _ (ω₂ a).ne_zero))
  refine ⟨hmonomial.mul hden, ?_, ?_⟩
  · obtain ⟨_, ⟨f₀, rfl⟩, z, hz, hz0⟩ := hwitness
    let f := (td).shahidiSource hm hn s π₁ π₂ d⁻¹ f₀
    have hf : (td).shahidiSource hm hn s π₁ π₂ d f = f₀ := by
      dsimp only [f]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    refine ⟨_, ⟨f, rfl⟩, _, sourceJacquet_change F π₁ π₂ ω₂ ψ a s ℓ₁ ℓ₂ hω₂ μJ f z ?_,
      mul_ne_zero hweight₁ hz0⟩
    rwa [hf]
  · rintro _ ⟨f, rfl⟩
    let f₀ := (td).shahidiSource hm hn s π₁ π₂ d f
    have hPoint := hAt ((td).shahidiSourceEval hm hn s π₁ π₂ f₀) ⟨f₀, rfl⟩
    have hPointExist := hPoint
    obtain ⟨_, A, _, _, hA, _, _, _⟩ := hPointExist
    let fdom : (td).shahidiSourceDomain hm hn s π₁ π₂ μ :=
      ⟨f₀, mem_intertwiningDomain.mpr ⟨A, hA⟩⟩
    have hμ : IsModulusScaling hm hn (td).shahidiAbsoluteValue μ :=
      (td).isModulusScaling_padic hm hn μ
    let B₀ := (td).shahidiIntertwining hm hn s π₁ π₂ hμ hπ₁ hπ₂ fdom
    let B := (td).shahidiTarget hm hn s π₁ π₂ d⁻¹ B₀
    let c := RatFunc.eval (RingHom.id ℂ) x C
    obtain ⟨hc, z, z', hz, hz', he⟩ :=
      (PadicField.TopologicalData.satisfiesLeviLocalCoefficientEquation_shahidiSourceEval_iff
        (T := td) (μJ := μJ) (μJ' := μJ') s hμ hπ₁ hπ₂ ℓ₁.val ℓ₂.val fdom c).mp hPoint
    have hB : (td).shahidiTarget hm hn s π₁ π₂ d B = B₀ := by
      dsimp only [B]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hIntegral : HasIntertwiningIntegral (m + 1) (n + 1)
        (pairRepresentation hm hn π₁ π₂) μ ((td).shahidiSourceEval hm hn s π₁ π₂ f)
        (fun g => pairFlip.symm ((td).shahidiTargetEval hm hn s π₁ π₂ B g)) := by
      intro g
      have hg := (td).hasIntegral_shahidiIntertwining hm hn s hμ hπ₁ hπ₂ fdom (g * d⁻¹)
      change SmoothWeakIntegral.HasIntegral _ _ (fun X => (td).shahidiSourceEval hm hn s π₁ π₂ f
        (blockWeyl (m + 1) (n + 1) F.Carrier * intertwiningUnipotent (m + 1) (n + 1) F.Carrier X * g)) _
      simpa only [B, B₀, fdom, f₀, (td).shahidiTarget_apply,
        (td).shahidiSource_apply, mul_assoc, inv_mul_cancel, mul_one] using hg
    have hSource := sourceJacquet_change F π₁ π₂ ω₂ ψ a s ℓ₁ ℓ₂ hω₂ μJ f z hz
    have hTarget := targetJacquet_change F π₁ π₂ ω₁ ψ a s ℓ₁ ℓ₂ hω₁ μJ' B z' (by rwa [hB])
    change SatisfiesLeviLocalCoefficientEquation _ _ _ _ _ _ _ _ _ _
      (RatFunc.eval (RingHom.id ℂ) x ((rationalEpsilonMonomial central exponent : RatFunc ℂ) * C))
    rw [RationalEvaluation.eval_mul hmonomial hden, satisfiesLeviLocalCoefficientEquation_iff_mul]
    have hEval := eval_rationalEpsilonMonomial central exponent hx
    rw [hEval]
    refine ⟨mul_ne_zero (mul_ne_zero central.ne_zero (zpow_ne_zero _ hx)) hc,
      _, _, (jacquetWeight td a n m (-s) * (((ω₁ a : ℂˣ) : ℂ) ^ (n + 1))⁻¹) * z',
      hIntegral, hSource, ?_, ?_⟩
    · unfold HasLeviSwappedJacquetIntegral at hTarget ⊢
      rwa [swappedJacquetIntegrand_pairFlip_symm]
    · rw [jacquetWeight_change td a m n s, he]
      simp only [central, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
      have hω₁a := pow_ne_zero (n + 1) (ω₁ a).ne_zero
      field_simp
      ring

/-- Replacing `ψ` by `ψ(a ·)` multiplies the coefficient with fixed measures by
its central-character and spectral monomial. -/
theorem leviShahidiLocalCoefficient_change
    (hω₁ : Classification.HasGLCentralCharacter F.Carrier (m + 1) π₁ ω₁)
    (hω₂ : Classification.HasGLCentralCharacter F.Carrier (n + 1) π₂ ω₂)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂) {C : RatFunc ℂ}
    (h : (td).IsLeviShahidiLocalCoefficient π₁ π₂ ψ μ μJ μJ' C) :
    (td).IsLeviShahidiLocalCoefficient π₁ π₂ (ψ.scale a) μ μJ μJ'
      (fixedMeasureMonomial F m n ω₁ ω₂ a * C) := by
  let e₁ := characterChangeFunctionalEquiv ψ π₁ a
  let e₂ := characterChangeFunctionalEquiv ψ π₂ a
  obtain ⟨⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hn₁, hn₂⟩, hC⟩ := h
  have nonzero_image {k : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
      {π : Representation ℂ (GeneralLinear (k + 1) F.Carrier) V}
      {ℓ : glFunctionals ψ k π} (hℓ : ℓ.val ≠ 0) :
      (characterChangeFunctionalEquiv ψ π a ℓ).val ≠ 0 := by
    intro hzero
    apply hℓ
    exact congrArg Subtype.val ((characterChangeFunctionalEquiv ψ π a).map_eq_zero_iff.mp
      (Subtype.ext hzero))
  refine ⟨⟨(e₁ ⟨ℓ₁, hℓ₁⟩).val, (e₁ ⟨ℓ₁, hℓ₁⟩).property,
    (e₂ ⟨ℓ₂, hℓ₂⟩).val, (e₂ ⟨ℓ₂, hℓ₂⟩).property, nonzero_image hn₁, nonzero_image hn₂⟩, ?_⟩
  intro j₁ hj₁ j₂ hj₂ hj₁ne hj₂ne
  let k₁ := e₁.symm ⟨j₁, hj₁⟩
  let k₂ := e₂.symm ⟨j₂, hj₂⟩
  have hk₁ : e₁ k₁ = ⟨j₁, hj₁⟩ := e₁.apply_symm_apply _
  have hk₂ : e₂ k₂ = ⟨j₂, hj₂⟩ := e₂.apply_symm_apply _
  have hk₁ne : k₁.val ≠ 0 := by
    intro hzero
    apply hj₁ne
    have heq : e₁ k₁ = 0 := by rw [show k₁ = 0 from Subtype.ext hzero, map_zero]
    exact congrArg Subtype.val (hk₁.symm.trans heq)
  have hk₂ne : k₂.val ≠ 0 := by
    intro hzero
    apply hj₂ne
    have heq : e₂ k₂ = 0 := by rw [show k₂ = 0 from Subtype.ext hzero, map_zero]
    exact congrArg Subtype.val (hk₂.symm.trans heq)
  have h' := localCoefficientFor_change F π₁ π₂ ω₁ ω₂ ψ a k₁ k₂ μ μJ μJ'
    hω₁ hω₂ hπ₁ hπ₂ (hC k₁.val k₁.property k₂.val k₂.property hk₁ne hk₂ne)
  change (td).IsLeviShahidiLocalCoefficientFor π₁ π₂ (ψ.scale a) μ μJ μJ' (e₁ k₁).val (e₂ k₂).val _ at h'
  rwa [hk₁, hk₂] at h'

end Langlands.Shahidi.LocalCoefficientCharacterChange
