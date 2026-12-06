import Langlands.Shimura.PEL.HarrisShelstadRankOneFiberInvariance
import Langlands.Shimura.PEL.HarrisShelstadRankOneOrbits
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The adjoint action on rank-one fiber measures -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

local notation "V" => ℝ × ℂ
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- The sign on the squared complex coordinate of the discriminant. -/
def rankOneSignatureSign (r : ℕ) : ℝ := if r = 1 then -1 else 1

@[simp] theorem rankOneSignatureSign_sq (r : ℕ) : rankOneSignatureSign r ^ 2 = 1 := by
  unfold rankOneSignatureSign
  split <;> norm_num

/-- The real coordinates of a traceless self-adjoint matrix for the signature. -/
def rankOneSignatureMatrix (r : ℕ) : V →ₗ[ℝ] Mat where
  toFun p := !![(p.1 : ℂ), p.2; (rankOneSignatureSign r : ℂ) * star p.2, -(p.1 : ℂ)]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_add, add_comm]
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul, mul_left_comm]

@[simp] theorem rankOneSignatureMatrix_one (x : ℝ) (z : ℂ) :
    rankOneSignatureMatrix 1 (x, z) = rankOneJHermitian x z := by
  simp [rankOneSignatureMatrix, rankOneSignatureSign, rankOneJHermitian]

private theorem adj_entries (r : ℕ) (X : Mat) :
    signatureAdjoint 2 r X =
      !![star (X 0 0), (rankOneSignatureSign r : ℂ) * star (X 1 0);
         (rankOneSignatureSign r : ℂ) * star (X 0 1), star (X 1 1)] := by
  rw [signatureAdjoint_eq, signatureMatrix]
  ext i j
  simp only [mul_diagonal, diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    rcases r with _ | _ | r <;>
    simp [rankOneSignatureSign, conjTranspose_apply]

private theorem adj_rankOneSignatureMatrix (r : ℕ) (p : V) :
    signatureAdjoint 2 r (rankOneSignatureMatrix r p) = rankOneSignatureMatrix r p := by
  have hs : (rankOneSignatureSign r : ℂ) ^ 2 = 1 := by
    exact_mod_cast rankOneSignatureSign_sq r
  rw [adj_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneSignatureMatrix, ← mul_assoc, ← pow_two, hs]

private theorem trace_rankOneSignatureMatrix (r : ℕ) (p : V) :
    (rankOneSignatureMatrix r p).trace = 0 := by
  simp [rankOneSignatureMatrix, trace_fin_two_of]

theorem det_rankOneSignatureMatrix (r : ℕ) (p : V) :
    (rankOneSignatureMatrix r p).det = -(rankOneQuadraticForm (rankOneSignatureSign r) p : ℂ) := by
  simp only [rankOneSignatureMatrix, LinearMap.coe_mk, AddHom.coe_mk, det_fin_two_of,
    rankOneQuadraticForm, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul]
  have hz : p.2 * star p.2 = (Complex.normSq p.2 : ℂ) := Complex.mul_conj p.2
  rw [mul_left_comm p.2, hz]
  ring

private def coordinates : Mat →ₗ[ℝ] V :=
  (Complex.reLm.comp (Matrix.entryLinearMap ℝ ℂ 0 0)).prod (Matrix.entryLinearMap ℝ ℂ 0 1)

@[simp] private theorem coordinates_matrix (r : ℕ) (p : V) :
    coordinates (rankOneSignatureMatrix r p) = p := by
  simp [coordinates, rankOneSignatureMatrix]

private theorem matrix_coordinates (r : ℕ) (X : Mat)
    (htr : X.trace = 0) (hadj : signatureAdjoint 2 r X = X) :
    rankOneSignatureMatrix r (coordinates X) = X := by
  rw [adj_entries] at hadj
  have h00 : star (X 0 0) = X 0 0 := congrArg (fun M : Mat => M 0 0) hadj
  have hx : ((X 0 0).re : ℂ) = X 0 0 := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im h00
      simp only [Complex.star_def, Complex.conj_im] at h
      simp [show (X 0 0).im = 0 by linarith]
  have hz : (rankOneSignatureSign r : ℂ) * star (X 0 1) = X 1 0 :=
    congrArg (fun M : Mat => M 1 0) hadj
  rw [trace_fin_two, add_eq_zero_iff_neg_eq] at htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankOneSignatureMatrix, coordinates, hx, htr]
  exact hz

private def conjugation (g : Matˣ) : Mat →ₗ[ℝ] Mat :=
  ((LinearMap.mul ℝ Mat).flip (g⁻¹ : Matˣ).val).comp (LinearMap.mul ℝ Mat g.val)

private theorem adj_unitary {r : ℕ} (g : signatureUnitary 2 r) :
    signatureAdjoint 2 r g.val.val = (g.val⁻¹).val := by
  have hg := (AlgebraInvolution.mem_unitary_iff (signatureAdjoint 2 r) g.val).mp g.property
  rw [← mul_one (g.val⁻¹).val, ← hg, ← mul_assoc, Units.inv_mul, one_mul]

private def adjointMap {r : ℕ} (g : signatureUnitary 2 r) : V →ₗ[ℝ] V :=
  coordinates.comp ((conjugation g.val).comp (rankOneSignatureMatrix r))

private theorem matrix_adjointMap {r : ℕ} (g : signatureUnitary 2 r) (p : V) :
    rankOneSignatureMatrix r (adjointMap g p) =
      g.val.val * rankOneSignatureMatrix r p * (g.val⁻¹).val := by
  apply matrix_coordinates
  · change (g.val.val * rankOneSignatureMatrix r p * (g.val⁻¹).val).trace = 0
    rw [trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul, trace_rankOneSignatureMatrix]
  · have hg' := adj_unitary g⁻¹
    change signatureAdjoint 2 r (g.val⁻¹).val = (g.val⁻¹⁻¹).val at hg'
    change signatureAdjoint 2 r (g.val.val * rankOneSignatureMatrix r p * (g.val⁻¹).val) =
      g.val.val * rankOneSignatureMatrix r p * (g.val⁻¹).val
    rw [AlgebraInvolution.apply_mul, AlgebraInvolution.apply_mul, hg', inv_inv,
      adj_rankOneSignatureMatrix, adj_unitary, mul_assoc]

private theorem adjointMap_inverse {r : ℕ} (g : signatureUnitary 2 r) (p : V) :
    adjointMap g⁻¹ (adjointMap g p) = p := by
  apply_fun rankOneSignatureMatrix r using
    Function.LeftInverse.injective (coordinates_matrix r)
  rw [matrix_adjointMap, matrix_adjointMap]
  change (g.val⁻¹).val * (g.val.val * rankOneSignatureMatrix r p * (g.val⁻¹).val) *
    (g.val⁻¹⁻¹).val = rankOneSignatureMatrix r p
  rw [inv_inv, ← mul_assoc _ (_ * _) _, ← mul_assoc _ _ (rankOneSignatureMatrix r p),
    Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]

/-- The conjugation action on real rank-one coordinates. -/
def rankOneAdjointEquiv {r : ℕ} (g : signatureUnitary 2 r) : V ≃ₗ[ℝ] V :=
  { adjointMap g with
    invFun := adjointMap g⁻¹
    left_inv := adjointMap_inverse g
    right_inv p := by
      change adjointMap g (adjointMap g⁻¹ p) = p
      simpa only [inv_inv] using adjointMap_inverse g⁻¹ p }

theorem rankOneSignatureMatrix_adjointEquiv {r : ℕ} (g : signatureUnitary 2 r) (p : V) :
    rankOneSignatureMatrix r (rankOneAdjointEquiv g p) =
      g.val.val * rankOneSignatureMatrix r p * (g.val⁻¹).val := matrix_adjointMap g p

theorem rankOneQuadraticForm_adjointEquiv {r : ℕ} (g : signatureUnitary 2 r) (p : V) :
    rankOneQuadraticForm (rankOneSignatureSign r) (rankOneAdjointEquiv g p) =
      rankOneQuadraticForm (rankOneSignatureSign r) p := by
  have h := congrArg Matrix.det (rankOneSignatureMatrix_adjointEquiv g p)
  have hunit : g.val.val.det * (g.val⁻¹).val.det = 1 := by rw [← det_mul, Units.mul_inv, det_one]
  rw [det_mul, det_mul, mul_right_comm, hunit, one_mul, det_rankOneSignatureMatrix,
    det_rankOneSignatureMatrix] at h
  exact Complex.ofReal_injective (neg_injective h)

private def discriminantBilin (ε : ℝ) : LinearMap.BilinForm ℝ V :=
  let x := LinearMap.fst ℝ ℝ ℂ
  let y := Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)
  let z := Complex.imLm.comp (LinearMap.snd ℝ ℝ ℂ)
  let m : LinearMap.BilinForm ℝ ℝ := LinearMap.mul ℝ ℝ
  m.comp x x + ε • (m.comp y y + m.comp z z)

private theorem discriminantBilin_apply (ε : ℝ) (p q : V) :
    discriminantBilin ε p q = p.1 * q.1 + ε * (p.2.re * q.2.re + p.2.im * q.2.im) := rfl

private theorem discriminantBilin_nondegenerate {ε : ℝ} (hε : ε ≠ 0) :
    (discriminantBilin ε).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro p hp
  have hx := hp (1, 0)
  have hy := hp (0, 1)
  have hz := hp (0, Complex.I)
  norm_num [discriminantBilin_apply] at hx hy hz
  exact Prod.ext hx (Complex.ext (hy.resolve_left hε) (hz.resolve_left hε))

private theorem two_mul_discriminantBilin (ε : ℝ) (p q : V) :
    2 * discriminantBilin ε p q = rankOneQuadraticForm ε (p + q) -
      rankOneQuadraticForm ε p - rankOneQuadraticForm ε q := by
  simp only [discriminantBilin_apply, rankOneQuadraticForm, Prod.fst_add, Prod.snd_add,
    Complex.normSq_apply, Complex.add_re, Complex.add_im]
  ring

private theorem abs_det_of_preserves_discriminant {ε : ℝ} (hε : ε ≠ 0) (L : V →ₗ[ℝ] V)
    (hL : ∀ p, rankOneQuadraticForm ε (L p) = rankOneQuadraticForm ε p) :
    |LinearMap.det L| = 1 := by
  let B := discriminantBilin ε
  have hcomp : B.comp L L = B := by
    apply LinearMap.BilinForm.ext
    intro p q
    change B (L p) (L q) = B p q
    have hp := two_mul_discriminantBilin ε (L p) (L q)
    rw [← map_add, hL, hL, hL, ← two_mul_discriminantBilin] at hp
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hp
  let b := Module.finBasis ℝ V
  have hb : (LinearMap.BilinForm.toMatrix b B).det ≠ 0 :=
    (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp (discriminantBilin_nondegenerate hε)
  have hd := congrArg (fun D => (LinearMap.BilinForm.toMatrix b D).det) hcomp
  change (LinearMap.BilinForm.toMatrix b (B.comp L L)).det =
    (LinearMap.BilinForm.toMatrix b B).det at hd
  rw [LinearMap.BilinForm.toMatrix_comp b b B L L, det_mul, det_mul, det_transpose,
    LinearMap.det_toMatrix] at hd
  have hsq : (LinearMap.det L) ^ 2 = 1 := by
    apply mul_right_cancel₀ hb
    calc
      (LinearMap.det L) ^ 2 * _ = LinearMap.det L * (LinearMap.BilinForm.toMatrix b B).det *
          LinearMap.det L := by ring
      _ = 1 * _ := by rw [hd, one_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (one_pow 2).symm) with h | h <;> simp [h]

/-- Both the ambient volume and each rank-one fiber measure are invariant under conjugation. -/
def HarrisShelstadRankOneAdjointMeasureStatement : Prop :=
  ∀ (r : ℕ) (g : signatureUnitary 2 r),
    MeasurePreserving (rankOneAdjointEquiv g) volume volume ∧
    ∀ s : ℝ, MeasurePreserving (rankOneAdjointEquiv g)
      (rankOneFiberMeasure (rankOneSignatureSign r) s)
      (rankOneFiberMeasure (rankOneSignatureSign r) s)

theorem harrisShelstadRankOneAdjointMeasure : HarrisShelstadRankOneAdjointMeasureStatement := by
  intro r g
  let L := rankOneAdjointEquiv g
  have hd := abs_det_of_preserves_discriminant (ε := rankOneSignatureSign r)
    (by unfold rankOneSignatureSign; split <;> norm_num) L.toLinearMap
    (rankOneQuadraticForm_adjointEquiv g)
  have hvol : MeasurePreserving L volume volume := by
    refine ⟨L.toContinuousLinearEquiv.continuous.measurable, ?_⟩
    change Measure.map L.toLinearMap volume = volume
    have : Measure.IsAddHaarMeasure (volume : Measure V) := by
      change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℂ))
      infer_instance
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (LinearEquiv.isUnit_det' L).ne_zero,
      abs_inv, hd, inv_one, ENNReal.ofReal_one, one_smul]
  exact ⟨hvol, harrisShelstadRankOneFiberInvariance (rankOneSignatureSign r)
    (rankOneSignatureSign_sq r) L.toContinuousLinearEquiv.toHomeomorph hvol
    (rankOneQuadraticForm_adjointEquiv g)⟩

end Langlands.Shimura.KottwitzReal
