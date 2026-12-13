import Langlands.Covering.KazhdanPatterson.KPRankTwoTargetDichotomy
import Langlands.Covering.KazhdanPatterson.KPRealTwistTransport
import Langlands.Covering.KazhdanPatterson.KPUnitPowerMeasure
import Langlands.Representation.Classification.MultisegmentConstituentCharacterTwistCompatibilityProof

/-! # Character parameters at the two exceptional ratios -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Classification

/-- The positive half power of the residue-normalized absolute value. -/
def rankTwoHalfNorm (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Fˣ →* ℂˣ :=
  kpRealPowerCharacter (scalar (n := 1)) (1 / 2)

/-- An exceptional pair with common twist `η`, in either order. -/
def IsRankTwoExceptionalPair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : Fin 2 → Fˣ →* ℂˣ) (η : Fˣ →* ℂˣ) : Prop :=
  (χ 0 = η * rankTwoHalfNorm F ∧ χ 1 = η / rankTwoHalfNorm F) ∨
  (χ 1 = η * rankTwoHalfNorm F ∧ χ 0 = η / rankTwoHalfNorm F)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {χ : Fin 2 → Fˣ →* ℂˣ} {η : Fˣ →* ℂˣ} {n : ℕ}

theorem rankTwoHalfNorm_sq : rankTwoHalfNorm F ^ 2 = kpAbsoluteValueCharacter F := by
  rw [sq, rankTwoHalfNorm, ← kpRealPowerCharacter_add, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
  ext z
  rw [coe_kpRealPowerCharacter, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
    pow_one, Real.rpow_one, kpAbsoluteValueCharacter_apply]

theorem rankTwoHalfNorm_open : IsOpen ((rankTwoHalfNorm F).ker : Set Fˣ) :=
  isOpen_ker_kpRealPowerCharacter _ GeneralLinear.scalarContinuous.continuous _

theorem rankTwoHalfNorm_root [NeZero n] (z : rootsOfUnity n F) : rankTwoHalfNorm F z = 1 := by
  have hz : (z.val : F) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, show z.val ^ n = 1 from z.property]; rfl
  apply Units.ext
  rw [rankTwoHalfNorm, coe_kpRealPowerCharacter, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin, pow_one, residueAbs_eq_one_of_pow_eq_one (NeZero.ne n) hz,
    Real.one_rpow, Complex.ofReal_one, Units.val_one]

private theorem recover_twist {G : Type} [CommGroup G] {a b c : G} (h : a / b = c ^ 2) :
    a = b * c * c := by rw [div_eq_iff_eq_mul.mp h, sq, mul_comm _ b, mul_assoc]

/-- Each exceptional ratio determines a common smooth twist. -/
theorem exists_rankTwoExceptionalPair (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
    (hg : ¬ IsRankTwoNonexceptional χ) :
    ∃ η : Fˣ →* ℂˣ, IsOpen (η.ker : Set Fˣ) ∧ IsRankTwoExceptionalPair χ η := by
  by_cases h : χ 0 / χ 1 = kpAbsoluteValueCharacter F
  · rw [← rankTwoHalfNorm_sq] at h
    refine ⟨χ 1 * rankTwoHalfNorm F, isOpen_ker_mul_of_isOpen (ho 1) rankTwoHalfNorm_open,
      Or.inl ⟨?_, (mul_div_cancel_right (χ 1) (rankTwoHalfNorm F)).symm⟩⟩
    exact recover_twist (a := χ 0) (b := χ 1) (c := rankTwoHalfNorm F) h
  · have h' : χ 1 / χ 0 = kpAbsoluteValueCharacter F := by
      have he : χ 0 / χ 1 = (kpAbsoluteValueCharacter F)⁻¹ :=
        Classical.byContradiction fun hh => hg ⟨h, hh⟩
      exact (inv_div (χ 0) (χ 1)).symm.trans ((congrArg Inv.inv he).trans (inv_inv (kpAbsoluteValueCharacter F)))
    rw [← rankTwoHalfNorm_sq] at h'
    refine ⟨χ 0 * rankTwoHalfNorm F, isOpen_ker_mul_of_isOpen (ho 0) rankTwoHalfNorm_open,
      Or.inr ⟨?_, (mul_div_cancel_right (χ 0) (rankTwoHalfNorm F)).symm⟩⟩
    exact recover_twist (a := χ 1) (b := χ 0) (c := rankTwoHalfNorm F) h'

theorem IsRankTwoExceptionalPair.product (h : IsRankTwoExceptionalPair χ η) : χ 0 * χ 1 = η ^ 2 := by
  have hh (a b : Fˣ →* ℂˣ) : a * b * (a / b) = a ^ 2 := by
    erw [mul_comm a b, mul_assoc, mul_left_comm, mul_div_cancel b a, sq]
  rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · rw [h₀, h₁, hh]
  · erw [mul_comm (χ 0) (χ 1), h₀, h₁, hh]

theorem IsRankTwoExceptionalPair.root [NeZero n] (h : IsRankTwoExceptionalPair χ η)
    (i : Fin 2) (z : rootsOfUnity n F) : χ i z = η z := by
  rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ <;> fin_cases i <;> simp [h₀, h₁, rankTwoHalfNorm_root]

variable {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear 2 F) W}

/-- An embedded irreducible inherits the product character of a principal series. -/
theorem rankTwo_scalar_of_embedding (hi : π.IsIrreducible) {ω : Fˣ →* ℂˣ}
    (hw : HasScalarCharacter π scalar ω) (f : π.IntertwiningMap (rankTwoLinearPrincipal χ))
    (hf : Function.Injective f) : ω = χ 0 * χ 1 := by
  have : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible π
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  ext z
  have h : f (π (scalar z) v) = rankTwoLinearPrincipal χ (scalar z) (f v) :=
    LinearMap.congr_fun (f.isIntertwining' _) v
  rw [hw, map_smul, rankTwoLinearPrincipal_scalar χ] at h
  exact smul_left_injective ℂ ((map_ne_zero_iff f hf).mpr hv) h

/-- Unless the scalar character has a square root nontrivial on the roots of unity,
both inducing characters descend through the power map on its image. -/
theorem IsRankTwoExceptionalTarget.parameters [NeZero n] (ht : IsRankTwoExceptionalTarget π)
    (hi : π.IsIrreducible) {ω : Fˣ →* ℂˣ} (hw : HasScalarCharacter π scalar ω) :
    (∃ (χ : Fin 2 → Fˣ →* ℂˣ) (η : Fˣ →* ℂˣ), (∀ i, IsOpen ((χ i).ker : Set Fˣ)) ∧
      IsOpen (η.ker : Set Fˣ) ∧ IsRankTwoExceptionalPair χ η ∧ ω = η ^ 2 ∧
      (∀ i (z : rootsOfUnity n F), χ i z = 1) ∧
      ∃ f : π.IntertwiningMap (rankTwoLinearPrincipal χ), Function.Injective f) ∨
    ∃ η : Fˣ →* ℂˣ, (∀ z, ω z = η z ^ 2) ∧ ∃ a : rootsOfUnity n F, η a ≠ 1 := by
  obtain ⟨χ, ho, hg, f, hf⟩ := ht
  obtain ⟨η, he, hp⟩ := exists_rankTwoExceptionalPair ho hg
  have hω := (rankTwo_scalar_of_embedding hi hw f hf).trans hp.product
  by_cases h : ∃ a : rootsOfUnity n F, η a ≠ 1
  · exact Or.inr ⟨η, fun z => by rw [hω, MonoidHom.pow_apply], h⟩
  · push Not at h
    exact Or.inl ⟨χ, η, ho, he, hp, hω, fun i z => (hp.root i z).trans (h z), f, hf⟩

end Langlands.KazhdanPatterson
