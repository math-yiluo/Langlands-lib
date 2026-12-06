import Langlands.Shimura.Unitary.Domain
import Langlands.Shimura.Unitary.SignatureCentralizerTraceForm
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # The central cover of a signature unitary group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open scoped ComplexConjugate Matrix

variable (n r : ℕ)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => signatureUnitary n r

private theorem norm_det_signatureUnitary (g : U) : ‖g.val.val.det‖ = 1 := by
  have hg : g.val.val * signatureAdjoint n r g.val.val = 1 := by
    simpa using ((signatureAdjoint n r).mem_unitary_iff g.val).mp g.property
  have hu := congrArg Matrix.det hg
  rw [signatureAdjoint_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose, Matrix.det_one] at hu
  have hJ := congrArg Matrix.det (signatureMatrix_sq n r)
  rw [Matrix.det_mul, Matrix.det_one] at hJ
  have h : g.val.val.det * conj g.val.val.det = 1 := by
    change g.val.val.det * (Matrix.det (signatureMatrix n r) * conj g.val.val.det *
      Matrix.det (signatureMatrix n r)) = 1 at hu
    rw [show Matrix.det (signatureMatrix n r) * conj g.val.val.det *
        Matrix.det (signatureMatrix n r) =
        (Matrix.det (signatureMatrix n r) * Matrix.det (signatureMatrix n r)) *
          conj g.val.val.det by ring, hJ, one_mul] at hu
    exact hu
  rw [Complex.mul_conj', ← Complex.ofReal_pow] at h
  have hs : ‖g.val.val.det‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h)
  nlinarith [norm_nonneg g.val.val.det]

/-- The determinant of a signature unitary matrix takes values in the unit circle. -/
def signatureDeterminant : U →* Circle where
  toFun g := ⟨g.val.val.det, mem_sphere_zero_iff_norm.mpr (norm_det_signatureUnitary n r g)⟩
  map_one' := Circle.ext Matrix.det_one
  map_mul' g h := Circle.ext (Matrix.det_mul g.val.val h.val.val)

/-- The circle of scalar unitary matrices. -/
def signatureCircleScalar : Circle →* U where
  toFun z := ⟨Matrix.GeneralLinearGroup.scalar (Fin n) (Circle.toUnits z), by
    rw [signatureUnitary, AlgebraInvolution.mem_unitary_iff]
    change Matrix.diagonal (fun _ : Fin n => (z : ℂ)) *
      signatureAdjoint n r (Matrix.diagonal (fun _ : Fin n => (z : ℂ))) = _
    rw [signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext _
    change (z : ℂ) * conj (z : ℂ) = 1
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]⟩
  map_one' := Subtype.ext (map_one ((Matrix.GeneralLinearGroup.scalar (Fin n)).comp Circle.toUnits))
  map_mul' z w :=
    Subtype.ext (map_mul ((Matrix.GeneralLinearGroup.scalar (Fin n)).comp Circle.toUnits) z w)

theorem signatureCircleScalar_commute (z : Circle) (g : U) :
    Commute (signatureCircleScalar n r z) g :=
  Subtype.ext (Matrix.GeneralLinearGroup.scalar_commute (Circle.toUnits z) g.val)

@[simp] theorem signatureDeterminant_circleScalar (z : Circle) :
    signatureDeterminant n r (signatureCircleScalar n r z) = z ^ n := by
  apply Circle.ext
  change (Matrix.GeneralLinearGroup.scalar (Fin n) (Circle.toUnits z)).val.det =
    (z ^ n : Circle)
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.det_scalar,
    Fintype.card_fin, ← map_pow]
  rfl

/-- The group preserving the signature form and having determinant one. -/
abbrev signatureDetOne := (signatureDeterminant n r).ker

/-- Multiplication of a scalar unitary matrix and a determinant-one point. -/
def signatureUnitaryCentralCover : Circle × signatureDetOne n r →* U :=
  (signatureCircleScalar n r).noncommCoprod (signatureDetOne n r).subtype
    (fun z s => signatureCircleScalar_commute n r z s)

@[simp] theorem signatureUnitaryCentralCover_apply (z : Circle) (s : signatureDetOne n r) :
    signatureUnitaryCentralCover n r (z, s) = signatureCircleScalar n r z * s.val := rfl

private theorem circle_pow_surjective (hn : 0 < n) :
    Function.Surjective (fun z : Circle => z ^ n) := by
  intro z
  refine ⟨Circle.exp (Complex.arg z / n), ?_⟩
  change Circle.exp (Complex.arg z / n) ^ n = z
  rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
  apply Circle.ext
  simpa only [Circle.coe_exp, Circle.norm_coe, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I (z : ℂ)

/-- A root of the determinant gives a scalar times determinant-one decomposition. -/
theorem signatureUnitaryCentralCover_surjective (hn : 0 < n) :
    Function.Surjective (signatureUnitaryCentralCover n r) := by
  intro g
  obtain ⟨z, hz⟩ := circle_pow_surjective n hn (signatureDeterminant n r g)
  change z ^ n = signatureDeterminant n r g at hz
  let s : signatureDetOne n r := ⟨(signatureCircleScalar n r z)⁻¹ * g, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, signatureDeterminant_circleScalar, hz,
      inv_mul_cancel]⟩
  exact ⟨(z, s), mul_inv_cancel_left _ _⟩

/-- The kernel pairs a scalar root of unity with its inverse in the determinant-one group. -/
theorem mem_signatureUnitaryCentralCover_ker_iff (z : Circle) (s : signatureDetOne n r) :
    (z, s) ∈ (signatureUnitaryCentralCover n r).ker ↔
      z ^ n = 1 ∧ s.val = signatureCircleScalar n r z⁻¹ := by
  change signatureCircleScalar n r z * s.val = 1 ↔ _
  constructor
  · intro h
    have hs : s.val = signatureCircleScalar n r z⁻¹ := by
      rw [map_inv, eq_inv_iff_mul_eq_one]
      exact (mul_eq_one_comm.mp h)
    refine ⟨?_, hs⟩
    have hdet := congrArg (signatureDeterminant n r) h
    simpa only [map_mul, map_one, signatureDeterminant_circleScalar,
      MonoidHom.mem_ker.mp s.property, mul_one] using hdet
  · rintro ⟨_, hs⟩
    rw [hs, map_inv, mul_inv_cancel]

theorem finite_signatureUnitaryCentralCover_ker (hn : 0 < n) :
    Finite (signatureUnitaryCentralCover n r).ker := by
  have : NeZero n := ⟨hn.ne'⟩
  let f (x : (signatureUnitaryCentralCover n r).ker) : rootsOfUnity n ℂ :=
    ⟨Circle.toUnits x.val.1, (mem_rootsOfUnity _ _).mpr (by
      have hx := ((mem_signatureUnitaryCentralCover_ker_iff n r _ _).mp x.property).1
      rw [← map_pow, hx, map_one])⟩
  apply Finite.of_injective f
  intro x y heq
  have hz : x.val.1 = y.val.1 := Circle.ext
    (congrArg (fun u : rootsOfUnity n ℂ => u.val.val) heq)
  have hsₓ := ((mem_signatureUnitaryCentralCover_ker_iff n r _ _).mp x.property).2
  have hsᵧ := ((mem_signatureUnitaryCentralCover_ker_iff n r _ _).mp y.property).2
  exact Subtype.ext (Prod.ext hz (Subtype.ext (by rw [hsₓ, hsᵧ, hz])))

theorem signatureUnitaryCentralCover_ker_le_center :
    (signatureUnitaryCentralCover n r).ker ≤ Subgroup.center (Circle × signatureDetOne n r) := by
  rintro ⟨z, s⟩ h
  obtain ⟨_, hs⟩ := (mem_signatureUnitaryCentralCover_ker_iff n r z s).mp h
  apply Subgroup.mem_center_iff.mpr
  intro ⟨w, t⟩
  refine Prod.ext (mul_comm w z) (Subtype.ext ?_)
  change t.val * s.val = s.val * t.val
  rw [hs]
  exact (signatureCircleScalar_commute n r z⁻¹ t.val).symm

/-- An `n`th root of unity, as a scalar in the determinant-one group. -/
def signatureDetOneScalar (z : Circle) (hz : z ^ n = 1) : signatureDetOne n r :=
  ⟨signatureCircleScalar n r z, MonoidHom.mem_ker.mpr
    ((signatureDeterminant_circleScalar n r z).trans hz)⟩

/-- Restriction along the central cover identifies the group actions that descend.
The same scalar root of unity must act equally in the two factors. -/
theorem existsUnique_signatureUnitary_action_iff {H : Type*} [Group H] (hn : 0 < n)
    (χ : Circle →* H) (π : signatureDetOne n r →* H)
    (hcomm : ∀ z s, Commute (χ z) (π s)) :
    (∃! ρ : U →* H, ρ.comp (signatureUnitaryCentralCover n r) = χ.noncommCoprod π hcomm) ↔
      ∀ z (hz : z ^ n = 1), χ z = π (signatureDetOneScalar n r z hz) := by
  let f := χ.noncommCoprod π hcomm
  let cover := signatureUnitaryCentralCover n r
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ, hρ, _⟩ z hz
    have h₁ : ρ (signatureCircleScalar n r z) = χ z := by
      simpa [MonoidHom.noncommCoprod_apply] using DFunLike.congr_fun hρ (z, 1)
    have h₂ := DFunLike.congr_fun hρ (1, signatureDetOneScalar n r z hz)
    simpa [MonoidHom.noncommCoprod_apply, signatureDetOneScalar, h₁] using h₂
  intro hmatch
  have hker : cover.ker ≤ f.ker := by
    rintro ⟨z, s⟩ h
    obtain ⟨hz, hs⟩ := (mem_signatureUnitaryCentralCover_ker_iff n r z s).mp h
    have hs' : s = (signatureDetOneScalar n r z hz)⁻¹ :=
      Subtype.ext (hs.trans (map_inv _ _))
    change χ z * π s = 1
    rw [hs', map_inv, hmatch z hz, mul_inv_cancel]
  let e := QuotientGroup.liftEquiv cover.ker (signatureUnitaryCentralCover_surjective n r hn) rfl
  refine ⟨(QuotientGroup.lift cover.ker f hker).comp e.symm.toMonoidHom, ?_, ?_⟩
  · ext x
    have he : e (QuotientGroup.mk x) = cover x := rfl
    change QuotientGroup.lift cover.ker f hker (e.symm (cover x)) = f x
    rw [← he, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']
  · intro ρ hρ
    ext g
    obtain ⟨x, rfl⟩ := signatureUnitaryCentralCover_surjective n r hn g
    have he : e (QuotientGroup.mk x) = cover x := rfl
    change ρ (cover x) = QuotientGroup.lift cover.ker f hker (e.symm (cover x))
    rw [← he, MulEquiv.symm_apply_apply, QuotientGroup.lift_mk']
    exact DFunLike.congr_fun hρ x

end Langlands.Shimura
