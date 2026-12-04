import Langlands.Shimura.Unitary.HarrisUnitaryLieModel
import Langlands.LinearAlgebra.RealFormMultilinearExtension

/-!
# The real Lie model as a real form of the complexified Lie algebra

The real Lie model `S = HarrisUnitaryLieModel n I d` of skew tuples `σ Y = -Y` is a real form of
the complex Lie algebra `HarrisUnitaryLieAlgebra n I`: the inclusion is `Y ↦ Y`, the real part
is `X ↦ (X - σ X) / 2` and the imaginary part is `X ↦ re (-i X)`
(`harrisUnitaryLieRealForm`).

The real and imaginary parts of an element of the compact Lie algebra `harrisUnitaryCompactLie`
commute with the signature matrix at the distinguished index
(`harrisUnitaryLieRealForm_re_commute`, `harrisUnitaryLieRealForm_im_commute`).

The norm-one group acts on the model by conjugation, `Y ↦ g Y g⁻¹`
(`harrisUnitaryLieModelAd`), and the inclusion intertwines this action with the adjoint
representation `HarrisUnitaryGroup.adjoint` (`harrisUnitaryLieModelInclusion_ad`).
-/

noncomputable section

open NormedSpace
open scoped Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "σ" => harrisArchimedeanInvolution n I d
local notation "J" => signatureMatrix n (n - 1)
local notation "v" => harrisUnitaryMatrix (n := n) (I := I) (d := d)

omit [Fintype I] [DecidableEq I] in
private theorem ofReal_smul_tuple (c : ℝ) (X : M) : (c : ℂ) • X = c • X := by
  funext i
  ext a b
  simp [Complex.real_smul]

omit [Fintype I] [DecidableEq I] in
private theorem matrices_real_smul (c : ℝ) (X : L) : (c • X).matrices = c • X.matrices := by
  rw [← Complex.coe_smul, HarrisUnitaryLieAlgebra.matrices_smul, ofReal_smul_tuple]

private theorem star_I : star Complex.I = -Complex.I := Complex.conj_I

omit [Fintype I] in
/-- At the distinguished index the signature adjoint is `X ↦ J X* J` with `J` of signature
`(n - 1, 1)`. -/
theorem harrisArchimedeanInvolution_apply_self (X : M) : σ X d = J * star (X d) * J := by
  change signatureAdjoint n (if d = d then n - 1 else n) (X d) = _
  rw [ite_eq_left rfl]
  rfl

omit [Fintype I] in
private theorem sigma_commute {X : M} (h : X d * J = J * X d) : σ X d * J = J * σ X d := by
  have hs : J * star (X d) = star (X d) * J := by
    have h' := congrArg star h
    rwa [star_mul, star_mul, signatureMatrix_star] at h'
  rw [harrisArchimedeanInvolution_apply_self, mul_assoc (J * star (X d)) J J, signatureMatrix_sq,
    mul_one, ← mul_assoc J (J * star (X d)) J, ← mul_assoc J J (star (X d)), signatureMatrix_sq,
    one_mul, hs]

/-! ## The real form -/

variable (n I d) in
/-- The inclusion of the real Lie model in the complexified Lie algebra. -/
def harrisUnitaryLieModelInclusion : S →ₗ[ℝ] L where
  toFun Y := HarrisUnitaryLieAlgebra.mk (Y : M)
  map_add' _ _ := rfl
  map_smul' c Y := by
    apply HarrisUnitaryLieAlgebra.ext
    rw [RingHom.id_apply, matrices_real_smul, HarrisUnitaryLieAlgebra.matrices_mk,
      HarrisUnitaryLieAlgebra.matrices_mk, Submodule.coe_smul]

@[simp]
theorem matrices_harrisUnitaryLieModelInclusion (Y : S) :
    (harrisUnitaryLieModelInclusion n I d Y).matrices = (Y : M) := rfl

theorem harrisUnitaryLieModelInclusion_injective :
    Function.Injective (harrisUnitaryLieModelInclusion n I d) := fun _ _ h =>
  Subtype.ext (congrArg HarrisUnitaryLieAlgebra.matrices h)

variable (n I d) in
/-- The real part `X ↦ (X - σ X) / 2` of the complexified Lie algebra. -/
def harrisUnitaryLieRealPart : L →ₗ[ℝ] S where
  toFun X := ⟨(2 : ℝ)⁻¹ • (X.matrices - σ X.matrices), by
    rw [mem_harrisUnitaryLieModel_iff, (σ).apply_smul, map_sub (σ).linear]
    change (2 : ℝ)⁻¹ • (σ X.matrices - σ (σ X.matrices)) =
      -((2 : ℝ)⁻¹ • (X.matrices - σ X.matrices))
    rw [(σ).apply_apply, ← smul_neg, neg_sub]⟩
  map_add' X Y := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • ((X + Y).matrices - σ (X + Y).matrices) =
      (2 : ℝ)⁻¹ • (X.matrices - σ X.matrices) + (2 : ℝ)⁻¹ • (Y.matrices - σ Y.matrices)
    rw [HarrisUnitaryLieAlgebra.matrices_add, (σ).apply_add, ← smul_add]
    congr 1
    abel
  map_smul' c X := by
    apply Subtype.ext
    change (2 : ℝ)⁻¹ • ((c • X).matrices - σ (c • X).matrices) =
      c • ((2 : ℝ)⁻¹ • (X.matrices - σ X.matrices))
    rw [matrices_real_smul, (σ).apply_smul, ← smul_sub, smul_comm]

theorem coe_harrisUnitaryLieRealPart (X : L) :
    (harrisUnitaryLieRealPart n I d X : M) = (2 : ℝ)⁻¹ • (X.matrices - σ X.matrices) := rfl

theorem harrisUnitaryLieRealPart_inclusion (Y : S) :
    harrisUnitaryLieRealPart n I d (harrisUnitaryLieModelInclusion n I d Y) = Y := by
  apply Subtype.ext
  change (2 : ℝ)⁻¹ • ((Y : M) - σ (Y : M)) = (Y : M)
  rw [mem_harrisUnitaryLieModel_iff.mp Y.property, sub_neg_eq_add, ← two_smul ℝ (Y : M),
    smul_smul]
  norm_num

/-- Multiplication by `-i`, as a real-linear map. -/
private def negIMul : L →ₗ[ℝ] L where
  toFun X := -Complex.I • X
  map_add' X Y := smul_add _ X Y
  map_smul' c X := (smul_comm c (-Complex.I) X).symm

variable (n I d) in
/-- The real Lie model is a real form of the complexified Lie algebra, with real part
`X ↦ (X - σ X) / 2` and imaginary part `X ↦ re (-i X)`. -/
def harrisUnitaryLieRealForm : ComplexRealForm S L where
  incl := harrisUnitaryLieModelInclusion n I d
  re := harrisUnitaryLieRealPart n I d
  im := harrisUnitaryLieRealPart n I d ∘ₗ negIMul
  incl_re_add_I_smul_incl_im X := by
    apply HarrisUnitaryLieAlgebra.ext
    have hσ : σ (-Complex.I • X.matrices) = Complex.I • σ X.matrices := by
      rw [harrisUnitaryAdjoint_smul, star_neg, star_I, neg_neg]
    change (2 : ℝ)⁻¹ • (X.matrices - σ X.matrices) +
      Complex.I • ((2 : ℝ)⁻¹ • (-Complex.I • X.matrices - σ (-Complex.I • X.matrices))) =
      X.matrices
    rw [hσ]
    funext i
    ext a b
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, Complex.real_smul, neg_mul]
    push_cast
    linear_combination (-(X.matrices i a b + σ X.matrices i a b) / 2) * Complex.I_sq
  re_incl := harrisUnitaryLieRealPart_inclusion
  im_incl Y := by
    apply Subtype.ext
    have hσ : σ (-Complex.I • (Y : M)) = -Complex.I • (Y : M) := by
      rw [harrisUnitaryAdjoint_smul, mem_harrisUnitaryLieModel_iff.mp Y.property, star_neg,
        star_I, neg_neg, smul_neg, neg_smul]
    change (2 : ℝ)⁻¹ • (-Complex.I • (Y : M) - σ (-Complex.I • (Y : M))) = 0
    rw [hσ, sub_self, smul_zero]
  re_I_smul_incl Y := by
    apply Subtype.ext
    have hσ : σ (Complex.I • (Y : M)) = Complex.I • (Y : M) := by
      rw [harrisUnitaryAdjoint_smul, mem_harrisUnitaryLieModel_iff.mp Y.property, star_I,
        smul_neg, neg_smul, neg_neg]
    change (2 : ℝ)⁻¹ • (Complex.I • (Y : M) - σ (Complex.I • (Y : M))) = 0
    rw [hσ, sub_self, smul_zero]
  im_I_smul_incl Y := by
    have h : -Complex.I • (Complex.I • harrisUnitaryLieModelInclusion n I d Y) =
        harrisUnitaryLieModelInclusion n I d Y := by
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    change harrisUnitaryLieRealPart n I d
      (-Complex.I • (Complex.I • harrisUnitaryLieModelInclusion n I d Y)) = Y
    rw [h, harrisUnitaryLieRealPart_inclusion]

@[simp]
theorem harrisUnitaryLieRealForm_incl :
    (harrisUnitaryLieRealForm n I d).incl = harrisUnitaryLieModelInclusion n I d := rfl

@[simp]
theorem harrisUnitaryLieRealForm_re :
    (harrisUnitaryLieRealForm n I d).re = harrisUnitaryLieRealPart n I d := rfl

theorem harrisUnitaryLieRealForm_im_apply (X : L) :
    (harrisUnitaryLieRealForm n I d).im X = harrisUnitaryLieRealPart n I d (-Complex.I • X) :=
  rfl

/-! ## The compact Lie algebra -/

omit [Fintype I] [DecidableEq I] in
/-- The compact Lie algebra consists of the tuples whose distinguished component commutes with
the signature matrix. -/
theorem mem_harrisUnitaryCompactLie_iff {X : L} :
    X ∈ harrisUnitaryCompactLie n I d ↔ X.matrices d * J = J * X.matrices d :=
  Iff.rfl

/-- The real part of an element of the compact Lie algebra commutes with the signature matrix
at the distinguished index. -/
theorem harrisUnitaryLieRealForm_re_commute {X : L} (hX : X ∈ harrisUnitaryCompactLie n I d) :
    ((harrisUnitaryLieRealForm n I d).re X : M) d * J =
      J * ((harrisUnitaryLieRealForm n I d).re X : M) d := by
  have h : X.matrices d * J = J * X.matrices d := mem_harrisUnitaryCompactLie_iff.mp hX
  change ((2 : ℝ)⁻¹ • (X.matrices - σ X.matrices)) d * J =
    J * ((2 : ℝ)⁻¹ • (X.matrices - σ X.matrices)) d
  rw [Pi.smul_apply, Pi.sub_apply, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, h,
    sigma_commute h]

/-- The imaginary part of an element of the compact Lie algebra commutes with the signature
matrix at the distinguished index. -/
theorem harrisUnitaryLieRealForm_im_commute {X : L} (hX : X ∈ harrisUnitaryCompactLie n I d) :
    ((harrisUnitaryLieRealForm n I d).im X : M) d * J =
      J * ((harrisUnitaryLieRealForm n I d).im X : M) d := by
  rw [harrisUnitaryLieRealForm_im_apply]
  exact harrisUnitaryLieRealForm_re_commute ((harrisUnitaryCompactLie n I d).smul_mem _ hX)

/-! ## The adjoint action on the model -/

omit [Fintype I] in
/-- The signature adjoint of a point of the norm-one group is its inverse. -/
theorem harrisArchimedeanInvolution_harrisUnitaryMatrix (g : G) : σ (v g) = v g⁻¹ := by
  have h : v g * σ (v g) = 1 := ((σ).mem_unitary_iff g.val).mp g.property
  have h' : v g⁻¹ * v g = 1 := Units.inv_mul g.val
  calc σ (v g) = (v g⁻¹ * v g) * σ (v g) := by rw [h', one_mul]
    _ = v g⁻¹ := by rw [mul_assoc, h, mul_one]

/-- Conjugation by a point of the norm-one group preserves the real Lie model. -/
theorem harrisUnitaryMatrix_conj_mem (g : G) {Y : M}
    (hY : Y ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M)) :
    v g * Y * v g⁻¹ ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ M) := by
  rw [mem_harrisUnitaryLieModel_iff] at hY ⊢
  have h1 : σ (v g) = v g⁻¹ := harrisArchimedeanInvolution_harrisUnitaryMatrix g
  have h2 : σ (v g⁻¹) = v g := by rw [← h1, (σ).apply_apply]
  rw [(σ).apply_mul, (σ).apply_mul, h1, h2, hY, neg_mul, mul_neg, mul_assoc]

/-- The adjoint action of the norm-one group on the real Lie model. -/
def harrisUnitaryLieModelAd (g : G) : S →ₗ[ℝ] S where
  toFun Y := ⟨v g * Y * v g⁻¹, harrisUnitaryMatrix_conj_mem g Y.property⟩
  map_add' Y Z := by
    apply Subtype.ext
    change v g * ((Y : M) + Z) * v g⁻¹ = v g * Y * v g⁻¹ + v g * Z * v g⁻¹
    rw [mul_add, add_mul]
  map_smul' c Y := by
    apply Subtype.ext
    change v g * (c • (Y : M)) * v g⁻¹ = c • (v g * Y * v g⁻¹)
    rw [mul_smul_comm, smul_mul_assoc]

theorem coe_harrisUnitaryLieModelAd (g : G) (Y : S) :
    (harrisUnitaryLieModelAd g Y : M) = v g * Y * v g⁻¹ := rfl

/-- The inclusion of the model intertwines conjugation with the adjoint representation. -/
theorem harrisUnitaryLieModelInclusion_ad (g : G) (Y : S) :
    harrisUnitaryLieModelInclusion n I d (harrisUnitaryLieModelAd g Y) =
      HarrisUnitaryGroup.adjoint n I d g (harrisUnitaryLieModelInclusion n I d Y) := rfl

end Langlands.Shimura
