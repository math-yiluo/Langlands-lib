import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.Shimura.Unitary.RealSplitting
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Order

/-! # Positivity of the real multiplier for the Harris signatures -/

noncomputable section

open NumberField Algebra Matrix
open scoped Classical ComplexOrder Matrix

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Langlands.Shimura

private theorem signatureMatrix_mulVec_of_support {n r : ℕ} (v : Fin n → ℂ)
    (hv : ∀ a : Fin n, ¬ a.val < r → v a = 0) :
    signatureMatrix n r *ᵥ v = v := by
  funext a
  rw [signatureMatrix, Matrix.mulVec_diagonal]
  by_cases ha : a.val < r
  · simp only [if_pos ha, one_mul]
  · simp only [if_neg ha, hv a ha, mul_zero]

private theorem multiplier_nonneg_of_supported_vector {n r : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (he : M * signatureMatrix n r * Mᴴ = (c : ℂ) • signatureMatrix n r)
    (v : Fin n → ℂ) (hv : v ≠ 0)
    (hs : ∀ a : Fin n, ¬ a.val < r → v a = 0)
    (ht : ∀ a : Fin n, ¬ a.val < r → (Mᴴ *ᵥ v) a = 0) :
    0 ≤ c := by
  let w := Mᴴ *ᵥ v
  have h : star w ⬝ᵥ w = (c : ℂ) • (star v ⬝ᵥ v) := by
    calc
      _ = star w ⬝ᵥ (signatureMatrix n r *ᵥ w) := by
        rw [signatureMatrix_mulVec_of_support w ht]
      _ = star v ⬝ᵥ ((M * signatureMatrix n r * Mᴴ) *ᵥ v) := by
        conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        simp only [w, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      _ = _ := by
        rw [he, Matrix.smul_mulVec, signatureMatrix_mulVec_of_support v hs, dotProduct_smul]
  have hw := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg w)).1
  have hx := (Complex.pos_iff.mp (dotProduct_star_self_pos_iff.mpr hv)).1
  have h' := congrArg Complex.re h
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at h'
  exact nonneg_of_mul_nonneg_left (h' ▸ hw) hx

private theorem exists_vector_killing_last {n : ℕ} (hn : 3 ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧
      (∀ a : Fin n, ¬ a.val < n - 1 → v a = 0) ∧
      (∀ a : Fin n, ¬ a.val < n - 1 → (Mᴴ *ᵥ v) a = 0) := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨n - 1, by omega⟩
  let e (b : Fin n) : Fin n → ℂ := Pi.single b 1
  let f : (Fin n → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj k).comp (Mᴴ).mulVecLin
  suffices ∃ v : Fin n → ℂ, v ≠ 0 ∧ (∀ a : Fin n, ¬ a.val < n - 1 → v a = 0) ∧ f v = 0 by
    obtain ⟨v, hne, hv, hf⟩ := this
    refine ⟨v, hne, hv, fun a ha => ?_⟩
    have h : a = k := Fin.ext (by have := a.isLt; change a.val = n - 1; omega)
    subst a
    exact hf
  have hne : i ≠ j := by
    intro h
    have ha := congrArg Fin.val h
    change 0 = 1 at ha
    omega
  have he (b : Fin n) (hb : b.val < n - 1) (a : Fin n) (ha : ¬ a.val < n - 1) :
      e b a = 0 := by
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    simp [e, Pi.single_apply, hab, Ne.symm hab]
  have hi : i.val < n - 1 := by dsimp [i]; omega
  have hj : j.val < n - 1 := by dsimp [j]; omega
  by_cases h : f (e i) = 0
  · refine ⟨e i, ?_, he i hi, h⟩
    intro hz
    have hzi := congrFun hz i
    simpa [e] using hzi
  · let v := f (e j) • e i - f (e i) • e j
    refine ⟨v, ?_, ?_, ?_⟩
    · intro hz
      have hZj := congrFun hz j
      exact h (by simpa [v, e, Pi.single_apply, hne, Ne.symm hne] using hZj)
    · intro a ha
      simp [v, he i hi a ha, he j hj a ha]
    · change f (f (e j) • e i - f (e i) • e j) = 0
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

section MatrixModel

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

private theorem harrisSimilitude_signature (g : HarrisRealGroup n I d) (i : I) :
    let M := (g.1.1.val) i
    let J := signatureMatrix n (if i = d then n - 1 else n)
    M * J * Mᴴ = ((g.1.2.val : ℝ) : ℂ) • J := by
  let M := g.1.1.val i
  let J := signatureMatrix n (if i = d then n - 1 else n)
  let c : ℝ := g.1.2.val
  have h := congrFun (((harrisArchimedeanInvolution n I d).mem_similitudes_iff g.1).mp g.2) i
  change M * (J * Mᴴ * J) = algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) c at h
  have hJ : J * J = 1 := signatureMatrix_sq n _
  change M * J * Mᴴ = (c : ℂ) • J
  calc
    _ = (M * (J * Mᴴ * J)) * J := by
      calc
        _ = M * (J * (Mᴴ * (J * J))) := by rw [hJ, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [mul_assoc]
    _ = _ := by
      rw [h, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      exact (IsScalarTower.algebraMap_smul ℂ c J).symm

/-- In the published rank range a real similitude has positive multiplier. -/
theorem harrisRealGroup_multiplier_positive (hn : 0 < n) (hr : 3 ≤ n ∨ ∃ i : I, i ≠ d)
    (g : HarrisRealGroup n I d) :
    0 < (g.1.2 : ℝ) := by
  apply lt_of_le_of_ne _ (Units.ne_zero g.1.2).symm
  rcases hr with h | ⟨i, hi⟩
  · let M := g.1.1.val d
    obtain ⟨v, hne, hv, hw⟩ := exists_vector_killing_last h M
    have hsig : M * signatureMatrix n (n - 1) * Mᴴ =
        ((g.1.2.val : ℝ) : ℂ) • signatureMatrix n (n - 1) := by
      simpa using harrisSimilitude_signature g d
    exact multiplier_nonneg_of_supported_vector M _ hsig v hne hv hw
  · let M := g.1.1.val i
    let k : Fin n := ⟨0, hn⟩
    let v : Fin n → ℂ := Pi.single k 1
    have hne : v ≠ 0 := by
      intro hz
      have h := congrFun hz k
      simpa [v] using h
    have hsig : M * signatureMatrix n n * Mᴴ =
        ((g.1.2.val : ℝ) : ℂ) • signatureMatrix n n := by
      simpa [hi] using harrisSimilitude_signature g i
    exact multiplier_nonneg_of_supported_vector M _ hsig v hne
      (fun a ha => (ha a.isLt).elim) (fun a ha => (ha a.isLt).elim)

end MatrixModel

namespace CentralSimpleUnitaryData

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The multiplier of an actual real point is positive under the Harris rank alternative. -/
theorem realMultiplier_positive (hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished)
    (g : D.rationalInvolution.Points ℝ) :
    0 < ((D.rationalInvolution.baseChange ℝ).multiplier g : ℝ) := by
  have h := harrisRealGroup_multiplier_positive (Nat.zero_lt_of_lt C.rank_gt_one) hr
    (C.realSimilitudesEquiv D.totallyRealBasis g)
  change 0 < ((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).multiplier
    (C.realSimilitudesEquiv D.totallyRealBasis g) : ℝ) at h
  exact (congrArg (fun c : ℝˣ => 0 < (c : ℝ))
    (C.realSimilitudesEquiv_multiplier D.totallyRealBasis g)).mp h

end CentralSimpleUnitaryData
end Langlands.Shimura
