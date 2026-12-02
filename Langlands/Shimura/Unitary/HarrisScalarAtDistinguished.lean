import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The factors commuting with the distinguished special unitary pair -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped Matrix

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

/-- The matrix unit at one real place of a Harris similitude. -/
def harrisMatrixAt (j : I) : HarrisRealGroup n I d →* (Matrix (Fin n) (Fin n) ℂ)ˣ where
  toFun g := MulEquiv.piUnits g.val.1 j
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp] theorem harrisMatrixAt_coe (g : HarrisRealGroup n I d) (j : I) :
    (harrisMatrixAt j g : Matrix (Fin n) (Fin n) ℂ) =
      (g.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j := rfl

theorem continuous_harrisMatrixAt (j : I) : Continuous (harrisMatrixAt (n := n) (d := d) j) := by
  exact (continuous_apply j).comp
    (ContinuousMulEquiv.piUnits.continuous.comp (continuous_fst.comp continuous_subtype_val))

private def scalarMatrixUnits (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (Units.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).toMonoidHom).range

/-- The subgroup of `K_∞` whose matrix is scalar at the distinguished place. -/
def harrisScalarAtDistinguished (n : ℕ) (I : Type*) [DecidableEq I] (d : I) :
    Subgroup (harrisKInfinity n I d) :=
  (scalarMatrixUnits n).comap ((harrisMatrixAt d).comp (harrisKInfinity n I d).subtype)

theorem mem_harrisScalarAtDistinguished_iff {k : harrisKInfinity n I d} :
    k ∈ harrisScalarAtDistinguished n I d ↔
      ∃ s : ℂˣ, (harrisMatrixAt d (k : HarrisRealGroup n I d) : Matrix (Fin n) (Fin n) ℂ) =
        (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  change (∃ s : ℂˣ, Units.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).toMonoidHom s =
      harrisMatrixAt d (k : HarrisRealGroup n I d)) ↔ _
  refine exists_congr fun s => ?_
  rw [Units.ext_iff]
  change (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) (s : ℂ) = _) ↔ _
  rw [Algebra.algebraMap_eq_smul_one]
  exact eq_comm

/-- The subgroup with scalar matrix at the distinguished place centralizes the
compact group of the distinguished factor. -/
theorem harrisDistinguishedCompact_commute_scalar
    (k : specialUnitaryCompact n (n - 1)) (h : harrisScalarAtDistinguished n I d) :
    Commute (harrisDistinguishedCompact d k) (h : harrisKInfinity n I d) := by
  obtain ⟨z, hz⟩ := mem_harrisScalarAtDistinguished_iff.mp h.property
  change harrisDistinguishedCompact d k * h.val = h.val * harrisDistinguishedCompact d k
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext j
    change ((harrisDistinguishedCompact d k).val.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j *
        (h.val.val.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j =
      (h.val.val.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j *
        ((harrisDistinguishedCompact d k).val.val.1 : I → Matrix (Fin n) (Fin n) ℂ) j
    rw [harrisDistinguishedCompact_matrices]
    by_cases hj : j = d
    · subst j
      rw [← harrisMatrixAt_coe, hz]
      simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
    · simp [Pi.mulSingle_eq_of_ne hj]
  · exact mul_comm _ _

/-- The same subgroup acts trivially by conjugation on the distinguished traceless
Lie ideal. -/
theorem harrisAd_scalarAtDistinguished (h : harrisScalarAtDistinguished n I d)
    (Y : sl (Fin n) ℂ) :
    harrisAd n I d h.val.val (harrisDistinguishedLie d Y) = harrisDistinguishedLie d Y := by
  obtain ⟨z, hz⟩ := mem_harrisScalarAtDistinguished_iff.mp h.property
  apply HarrisLieAlgebra.ext
  · rw [harrisAd_apply]
    change (1 : ℂ) * 0 * 1 = 0
    simp
  · funext j
    simp only [matrices_harrisAd, harrisDistinguishedLie_matrices, Pi.mul_apply]
    by_cases hj : j = d
    · subst j
      let u := harrisMatrixAt d (h.val.val : HarrisRealGroup n I d)
      simp only [Pi.single_eq_same]
      change (u : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ) *
          (↑u⁻¹ : Matrix (Fin n) (Fin n) ℂ) = (Y : Matrix (Fin n) (Fin n) ℂ)
      have he : (u : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ) =
          (Y : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) := by
        change (u : Matrix (Fin n) (Fin n) ℂ) = _ at hz
        rw [hz, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
      rw [he, mul_assoc, Units.mul_inv, mul_one]
    · simp [Pi.single_eq_of_ne hj]

private theorem harrisMatrixAt_mul_star (k : harrisKInfinity n I d) :
    (harrisMatrixAt d (k : HarrisRealGroup n I d) : Matrix (Fin n) (Fin n) ℂ) *
      star (harrisMatrixAt d (k : HarrisRealGroup n I d) : Matrix (Fin n) (Fin n) ℂ) =
      (((k.val.val.2 : ℝˣ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let u := (harrisMatrixAt d (k : HarrisRealGroup n I d) : Matrix (Fin n) (Fin n) ℂ)
  let J := signatureMatrix n (n - 1)
  have hk : u * J = J * u := harrisKInfinity_commute n I d k.property
  have hJ : star J = J := signatureMatrix_star n (n - 1)
  have hJ₂ : J * J = 1 := signatureMatrix_sq n (n - 1)
  have hs : J * star u = star u * J := by simpa only [star_mul, hJ] using congrArg star hk
  have h := congrFun ((harrisArchimedeanInvolution n I d).mem_similitudes_iff _ |>.mp
    k.val.property) d
  change u * (signatureAdjoint n (if d = d then n - 1 else n) u) =
    algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (k.val.val.2 : ℝ) at h
  rw [ite_eq_left rfl] at h
  change u * (J * star u * J) = _ at h
  rw [hs, mul_assoc (star u), hJ₂, mul_one, IsScalarTower.algebraMap_apply ℝ ℂ,
    Algebra.algebraMap_eq_smul_one] at h
  exact h

private theorem harrisKInfinity_multiplier_pos (hn : 0 < n) (k : harrisKInfinity n I d) :
    0 < ((k.val.val.2 : ℝˣ) : ℝ) := by
  let u := (harrisMatrixAt d (k : HarrisRealGroup n I d) : Matrix (Fin n) (Fin n) ℂ)
  let a : Fin n := ⟨0, hn⟩
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M a a).re) (harrisMatrixAt_mul_star k)
  change ((u * star u) a a).re = _ at h
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  exact lt_of_le_of_ne (h ▸ Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (u a b))
    (Ne.symm (Units.ne_zero _))

/-- Each element of `K_∞` is a product of an element of the distinguished compact special
unitary group and an element with scalar matrix at the distinguished place. -/
theorem harrisKInfinity_exists_distinguished_mul_scalar (hn : 0 < n) (k : harrisKInfinity n I d) :
    ∃ (g : specialUnitaryCompact n (n - 1)) (h : harrisScalarAtDistinguished n I d),
      harrisDistinguishedCompact d g * h.val = k := by
  let u := harrisMatrixAt d (k : HarrisRealGroup n I d)
  let ν : ℝ := k.val.val.2
  have hν : 0 < ν := harrisKInfinity_multiplier_pos hn k
  have hu : (u : Matrix (Fin n) (Fin n) ℂ) * star (u : Matrix (Fin n) (Fin n) ℂ) =
      (ν : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := harrisMatrixAt_mul_star k
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : Matrix (Fin n) (Fin n) ℂ).det hn
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hz
    exact (Matrix.isUnits_det_units u).ne_zero hz.symm
  have hnorm : Complex.normSq z = ν := by
    have H := congrArg Matrix.det hu
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← hz, Complex.star_def,
      Complex.mul_conj] at H
    change ((Complex.normSq.toMonoidHom (z ^ n) : ℝ) : ℂ) = _ at H
    rw [map_pow, ← Complex.ofReal_pow] at H
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) hν.le hn.ne').mp (Complex.ofReal_injective H)
  let s := Units.mk0 z hz0
  let a := Units.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).toMonoidHom s
  let w := a⁻¹ * u
  have hw : (w : Matrix (Fin n) (Fin n) ℂ) = z⁻¹ • (u : Matrix (Fin n) (Fin n) ℂ) := by
    change algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) z⁻¹ * (u : Matrix (Fin n) (Fin n) ℂ) = _
    exact (Algebra.smul_def _ _).symm
  have hunit : (w : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    apply w.isUnit.mem_unitary_iff_mul_star_self.mpr
    have hνz : (ν : ℂ) = z * star z := by rw [← hnorm, Complex.star_def, Complex.mul_conj]
    have hzstar : star z ≠ 0 := by simpa using hz0
    rw [hw, star_smul, Matrix.smul_mul, Matrix.mul_smul, hu, smul_smul, smul_smul,
      hνz, show star z⁻¹ = (star z)⁻¹ from map_inv₀ (starRingEnd ℂ) z]
    rw [show z⁻¹ * (star z)⁻¹ * (z * star z) = 1 by field_simp, one_smul]
  have hdet : (w : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    rw [hw, Matrix.det_smul, Fintype.card_fin, ← hz, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz0)]
  let g : specialUnitaryCompact n (n - 1) :=
    ⟨⟨w, hunit, hdet⟩, by
      change (w : Matrix (Fin n) (Fin n) ℂ) * signatureMatrix n (n - 1) =
        signatureMatrix n (n - 1) * (w : Matrix (Fin n) (Fin n) ℂ)
      have hcomm : (u : Matrix (Fin n) (Fin n) ℂ) * signatureMatrix n (n - 1) =
          signatureMatrix n (n - 1) * (u : Matrix (Fin n) (Fin n) ℂ) :=
        harrisKInfinity_commute n I d k.property
      rw [hw, Matrix.smul_mul, Matrix.mul_smul, hcomm]⟩
  have hg : harrisMatrixAt d (harrisDistinguishedCompact d g).val = w := by
    apply Units.ext
    simp only [harrisMatrixAt_coe, harrisDistinguishedCompact_matrices, Pi.mulSingle_eq_same]
    rfl
  let h := (harrisDistinguishedCompact d g)⁻¹ * k
  have hh : h ∈ harrisScalarAtDistinguished n I d := by
    change ∃ v : ℂˣ, Units.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).toMonoidHom v =
      harrisMatrixAt d (h : HarrisRealGroup n I d)
    refine ⟨s, ?_⟩
    change a = harrisMatrixAt d ((harrisDistinguishedCompact d g).val⁻¹ * k.val)
    rw [map_mul, map_inv, hg]
    change a = w⁻¹ * u
    have hc : Commute a u := by
      apply Units.ext
      exact Algebra.commutes (s : ℂ) (u : Matrix (Fin n) (Fin n) ℂ)
    rw [show w = a⁻¹ * u from rfl, mul_inv_rev, inv_inv, mul_assoc, hc.eq, ← mul_assoc,
      inv_mul_cancel, one_mul]
  exact ⟨g, ⟨h, hh⟩, by simp [h]⟩

end Langlands.Shimura
