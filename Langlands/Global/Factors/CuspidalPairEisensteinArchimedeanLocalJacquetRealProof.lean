import Langlands.Global.Factors.RealTwoBlockJacquetIdentity
import Langlands.Global.RankinSelberg.RealSlotBlockData

/-! # The local two-block Jacquet integral at a real place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Topology NNReal ENNReal

namespace Langlands.Global

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open RankinSelbergGlobal RealGodement RealGodementProfiles
open CuspidalPairEisenstein.LocalJacquet CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

variable {r t : ℕ}

namespace CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

/-! ## The open-cell Haar measure in rectangle coordinates -/

/-- Rectangle coordinates of `(t + 1) × (r + 1)` matrices. -/
def rectEquiv : (Fin (t + 1) × Fin (r + 1) → ℝ) ≃L[ℝ] Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ where
  toFun X := Matrix.of fun i j => X (i, j)
  invFun M p := M p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_rectMatrix
  continuous_invFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)

/-- The open-cell Haar measure and the self-dual product measure in rectangle coordinates differ by
a positive constant. -/
theorem exists_rectMeasure_eq_smul_openCellHaar (a : ℝˣ) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ → ℂ,
      ((letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) := borel _;
          Integrable F (openCellHaar ℝ r t)) ↔
        Integrable (fun X => F (Matrix.of fun i j => X (i, j))) (rectMeasure r t a)) ∧
      ∫ X, F (Matrix.of fun i j => X (i, j)) ∂(rectMeasure r t a) =
        (c : ℂ) * (letI : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) := borel _;
          ∫ M, F M ∂(openCellHaar ℝ r t)) := by
  let _ : MeasurableSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) := borel _
  have : BorelSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) := ⟨rfl⟩
  have : LocallyCompactSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → ℝ))
  have : SecondCountableTopology (Matrix (Fin (t + 1)) (Fin (r + 1)) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → ℝ))
  let e := rectEquiv (r := r) (t := t)
  let eM := e.toHomeomorph.toMeasurableEquiv
  have : (openCellHaar ℝ r t).IsAddHaarMeasure := by
    unfold openCellHaar
    infer_instance
  have : ((rectMeasure r t a).map e).IsAddHaarMeasure := e.isAddHaarMeasure_map _
  have hsmul := Measure.isAddLeftInvariant_eq_smul ((rectMeasure r t a).map e) (openCellHaar ℝ r t)
  set c := Measure.addHaarScalarFactor ((rectMeasure r t a).map e) (openCellHaar ℝ r t)
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hmap : Measure.map eM (rectMeasure r t a) = (c : ℝ≥0∞) • openCellHaar ℝ r t := by
    change Measure.map e (rectMeasure r t a) = _
    rw [hsmul]
    rfl
  refine ⟨c, hc, fun F => ⟨?_, ?_⟩⟩
  · change Integrable F (openCellHaar ℝ r t) ↔ Integrable (F ∘ eM) (rectMeasure r t a)
    rw [← integrable_map_equiv eM F, hmap, integrable_smul_measure (by simpa using hc.ne')
      ENNReal.coe_ne_top]
  · change ∫ X, F (eM X) ∂(rectMeasure r t a) = _
    rw [← integral_map_equiv eM F, hmap, integral_smul_measure, ENNReal.coe_toReal,
      Complex.real_smul]

theorem differentiable_twistedExponents_twist (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) :
    Differentiable ℂ fun s => twistedExponents z₁ z₂ s := by
  unfold twistedExponents
  refine differentiable_blockCat ?_ ?_
  · refine differentiable_pi.mpr fun i => (differentiable_const _).add ?_
    unfold shift₁
    exact (differentiable_id.mul_const _).div_const _
  · refine differentiable_pi.mpr fun j => (differentiable_const _).add ?_
    unfold shift₂
    exact ((differentiable_id.mul_const _).div_const _).neg

end CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

/-- **The local two-block Jacquet integral at a real place.** For real block lists `d₁`, `d₂` of
ranks `r + 1` and `t + 1`, a nonzero real additive parameter `a` and any `s₀ ∈ ℂ`, the Jacquet
integral of `GL_(r+t+2)(ℝ)` has a section induced from the exact Whittaker models of the standard
modules of `d₁` and `d₂`, convergent on a right half-plane and equal there to an entire function
nonzero at `s₀`. -/
theorem archimedeanTwoBlockJacquetReal : ArchimedeanTwoBlockJacquetRealStatement := by
  intro r t d₁ d₂ hr₁ hr₂ a s₀
  obtain ⟨p₁, z₁, he₁⟩ := RealLeviStages.exists_expand_eq_characterList d₁ hr₁
  obtain ⟨p₂, z₂, he₂⟩ := RealLeviStages.exists_expand_eq_characterList d₂ hr₂
  obtain ⟨φ, hφ, hmem, hne⟩ := exists_profile_jacquet_ne_zero hr₁ hr₂ he₁ he₂ a s₀
  have hF : ∀ (p : ℕ) (d : ComplexCharacterData), realInducedBlockAt (d₁ ++ d₂) p = some d →
      ∀ j : ℤ, |j| < |d.weight| → ∀ g, blockFourierCoefficient (r + t + 2) p j
        (standardSection (twistedExponents z₁ z₂ s₀) φ) g = 0 := by
    intro p d hd j hj g
    obtain ⟨d', hd', hw⟩ := realInducedBlockAt_twistedList hr₁ s₀ hd
    exact hmem.2 p d' hd' j (by rw [hw]; exact hj) g
  refine ⟨twoBlockSection (-a) p₁ p₂ z₁ z₂ φ,
    isInducedSection_twoBlockSection hr₁ hr₂ he₁ he₂ a hφ hF, ?_⟩
  obtain ⟨c, hc, hmeas⟩ := exists_rectMeasure_eq_smul_openCellHaar (r := r) (t := t) (-a)
  obtain ⟨σ, hσ⟩ := exists_integral_eq_canonicalJacquetFamily (-a) hφ z₁ z₂
  have hJ : Differentiable ℂ fun s => canonicalJacquetFamily (-a) hφ (twistedExponents z₁ z₂ s) 1 :=
    ((canonicalJacquetFamily_properties (-a) hφ).2.2.1 [] 1).comp
      (differentiable_twistedExponents_twist z₁ z₂)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hcJ : Differentiable ℂ fun s =>
      (c : ℂ)⁻¹ * canonicalJacquetFamily (-a) hφ (twistedExponents z₁ z₂ s) 1 :=
    hJ.const_mul _
  refine ⟨fun s => (c : ℂ)⁻¹ * canonicalJacquetFamily (-a) hφ (twistedExponents z₁ z₂ s) 1,
    fun s _ => (hcJ.analyticAt s).meromorphicAt, hcJ.analyticAt s₀,
    mul_ne_zero (inv_ne_zero hc') hne, σ, fun s hs => ?_⟩
  obtain ⟨hint, heq⟩ := hσ s hs
  simp only [neg_neg] at hint heq
  have hm := hmeas (jacquetIntegrand ℝ r t (fun x => (realScaledCharacter a).complex x)
    (twoBlockSection (-a) p₁ p₂ z₁ z₂ φ) s)
  refine ⟨hm.1.mpr hint, ?_⟩
  beta_reduce
  rw [← heq, hm.2, ← mul_assoc, inv_mul_cancel₀ hc', one_mul]

end Langlands.Global
