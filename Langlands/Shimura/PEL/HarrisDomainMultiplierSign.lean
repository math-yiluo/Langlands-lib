import Langlands.Shimura.PEL.HarrisFormArithmeticStatement
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient
import Langlands.Shimura.Unitary.RealSplitting

/-! # The real multiplier sign and rational points of the Harris group -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct Matrix

set_option maxHeartbeats 900000

namespace Langlands.Shimura

section MatrixGroup

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "σ" => harrisArchimedeanInvolution n I d
set_option quotPrecheck false in
local notation "ν" => (σ).multiplier

/-- In odd degree every real Harris similitude has positive multiplier.
This follows from the determinant of its equation at one real place. -/
theorem harrisRealMultiplier_pos_of_odd (hn : Odd n) (g : HarrisRealGroup n I d) :
    0 < (ν g : ℝ) := by
  let m : M := (g.val.1 : I → M) d
  let J := signatureMatrix n (n - 1)
  have h := congrFun (((σ).mem_similitudes_iff g.val).mp g.property) d
  change m * signatureAdjoint n (if d = d then n - 1 else n) m =
    algebraMap ℝ M ((g.val.2 : ℝˣ) : ℝ) at h
  rw [ite_eq_left rfl] at h
  change m * (J * star m * J) = algebraMap ℝ M ((g.val.2 : ℝˣ) : ℝ) at h
  rw [IsScalarTower.algebraMap_apply ℝ ℂ M, Algebra.algebraMap_eq_smul_one] at h
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.star_eq_conjTranspose,
    Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hJ : J.det * J.det = 1 := by rw [← Matrix.det_mul, signatureMatrix_sq, Matrix.det_one]
  have hmul : m.det * (J.det * star m.det * J.det) = ((Complex.normSq m.det : ℝ) : ℂ) := by
    calc
      _ = (m.det * star m.det) * (J.det * J.det) := by ring
      _ = _ := by rw [hJ, mul_one, Complex.star_def, Complex.mul_conj]
  rw [hmul] at hdet
  have hc : Complex.normSq m.det = ((g.val.2 : ℝˣ) : ℝ) ^ n := by
    apply Complex.ofReal_injective
    rw [hdet, Complex.ofReal_pow]
    rfl
  have hm : IsUnit m := g.val.1.isUnit.map (Pi.evalRingHom (fun _ : I => M) d)
  have hpos : 0 < ((g.val.2 : ℝˣ) : ℝ) ^ n := by
    rw [← hc]
    exact Complex.normSq_pos.mpr ((Matrix.isUnit_iff_isUnit_det m).mp hm).ne_zero
  exact hn.pow_pos_iff.mp hpos

end MatrixGroup

namespace CentralSimpleUnitaryData

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "σR" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "σ" => D.rationalInvolution

omit [IsScalarTower ℚ F A] in
/-- A negative real multiplier can be corrected by an actual rational
similitude when the arithmetic form classification holds. -/
theorem exists_rational_negative_of_real_negative (harith : PEL.HarrisFormArithmeticStatement D)
    (g : G) (hg : ((σR).multiplier g : ℝ) < 0) :
    ∃ γ : (σ).similitudes, ((σ).multiplier γ : ℚ) < 0 := by
  rcases Nat.even_or_odd n with he | ho
  · let G' := harrisNormalizeMultiplier n (E →+* ℝ) C.distinguished g
    have hG'neg : ((σR).multiplier G' : ℝ) < 0 := by
      change ((σR).multiplier ((harrisSplitCentralScalar n (E →+* ℝ) C.distinguished
        (harrisAbsMultiplierRoot n (E →+* ℝ) C.distinguished g))⁻¹ * g) : ℝ) < 0
      rw [map_mul, map_inv, harrisSplitCentralScalar_multiplier, Units.val_mul,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (sq_pos_of_ne_zero (Units.ne_zero _))) hg
    have ha := abs_multiplier_harrisNormalizeMultiplier n (E →+* ℝ) C.distinguished g
    have hG' : ((σR).multiplier G' : ℝ) = -1 := by
      rw [abs_of_neg hG'neg] at ha
      linarith
    let e := C.realSimilitudesEquiv D.totallyRealBasis
    let t := e.symm G'
    have ht := C.realSimilitudesEquiv_multiplier D.totallyRealBasis t
    change (σR).multiplier (e (e.symm G')) = ((σ).baseChange ℝ).multiplier t at ht
    rw [e.apply_symm_apply] at ht
    let s : PEL.LocallyStandardRegularForm σ :=
      { unit := -(1 : Aˣ)
        symmetric := by simp
        real_factor := ⟨t.val.1, by
          have h := (((σ).baseChange ℝ).mem_similitudes_iff t.val).mp t.property
          change _ = algebraMap ℝ (ℝ ⊗[ℚ] A) (((σ).baseChange ℝ).multiplier t : ℝ) at h
          rw [← ht, hG', map_neg, map_one] at h
          simpa only [Units.val_neg, Units.val_one, TensorProduct.tmul_neg,
            ← Algebra.TensorProduct.one_def] using h.symm⟩
        finite_factor := ⟨-1, 1, by
          simp [TensorProduct.tmul_neg, TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def]⟩ }
    let s₀ := PEL.LocallyStandardRegularForm.standard σ
    have := harith.2.1 he
    have hclass : PEL.LocallyStandardRegularForm.classOf σ s =
        PEL.LocallyStandardRegularForm.classOf σ s₀ := Subsingleton.elim _ _
    obtain ⟨a, c, hc, h⟩ := (PEL.LocallyStandardRegularForm.classOf_eq_iff σ s s₀).mp hclass
    have hmul : (a : A) * σ (a : A) = algebraMap ℚ A ((-c : ℚˣ) : ℚ) := by
      have h' := congrArg Neg.neg h
      simpa [s, s₀, PEL.LocallyStandardRegularForm.standard, mul_neg, neg_mul] using h'
    exact ⟨⟨(a, -c), ((σ).mem_similitudes_iff _).mpr hmul⟩, neg_lt_zero.mpr hc⟩
  · exact (not_lt_of_ge (harrisRealMultiplier_pos_of_odd ho g).le hg).elim

end CentralSimpleUnitaryData
end Langlands.Shimura
