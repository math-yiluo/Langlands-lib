import Langlands.Shimura.Unitary.KottwitzSatakeMatrixPositions
import Langlands.Shimura.Unitary.KottwitzSatakeUnipotentCayley
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Scalar extension of strict upper skew tensors -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS uT

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S] [Module.Finite ℚ A]
variable (f : BaseField p →ₐ[ℚ] S)

local notation "R" => S ⊗[ℚ] A
local notation "ρ" => σ.rationalInvolution.baseChange S
local notation "P" => matrixPositionProjection c f (fun k l : Fin n => k < l)

/-- Projection to the strict upper positions followed by skew symmetrization. -/
def upperSkewProjection (c : UnramifiedChart σ (rationalPrimePlace p) n) :
    R →ₗ[S] R :=
  (2 : S)⁻¹ • (LinearMap.id - (ρ).linear).comp
    (matrixPositionProjection c f (fun k l : Fin n => k < l))

omit [IsScalarTower E K A] in
theorem upperSkewProjection_apply (x : R) :
    upperSkewProjection f c x = (2 : S)⁻¹ • (P x - ρ (P x)) := rfl

variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p) (he : e.comp f = baseEmbedding p)

local notation "F" => upperTensorFiltration C e
local notation "V" => upperSkewTensor C e

include he in
private theorem strictUpperProjection_mem (x : R) : P x ∈ F 1 := by
  intro i k l hkl
  change C.coordinatesOver e (P x) i k l = 0
  have h : ¬ k < l := by
    change ¬ k.val < l.val
    omega
  rw [C.coordinatesOver_matrixPositionProjection f he, ite_eq_right h]

include he in
private theorem strictUpperProjection_eq_of_mem {x : R} (hx : x ∈ F 1) : P x = x := by
  apply C.coordinatesOver_injective e
  funext i
  ext k l
  change C.coordinatesOver e (P x) i k l = _
  rw [C.coordinatesOver_matrixPositionProjection f he]
  by_cases h : k < l
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    exact (hx i k l (by change ¬ k.val < l.val at h; omega)).symm

include he in
theorem upperSkewProjection_mem (hn : 0 < n) (x : R) :
    upperSkewProjection f c x ∈ V := by
  rw [upperSkewProjection_apply]
  refine (mem_upperSkewTensor_iff C e).mpr ⟨?_, ?_⟩
  · apply (F 1).smul_mem _ ((F 1).sub_mem (strictUpperProjection_mem f C e he x) ?_)
    have hrev (k l : Fin n) : l.rev < k.rev ↔ k < l := by
      change l.rev.val < k.rev.val ↔ k.val < l.val
      simp only [Fin.val_rev]
      have := k.isLt
      have := l.isLt
      omega
    rw [← matrixPositionProjection_involution C hn f he _ hrev]
    exact strictUpperProjection_mem f C e he (ρ x)
  · rw [AlgebraInvolution.apply_smul, show ρ (P x - ρ (P x)) = ρ (P x) - P x by
      exact ((ρ).linear.map_sub _ _).trans (congrArg (ρ (P x) - ·) ((ρ).apply_apply _)),
      ← neg_sub, smul_neg]

include he in
theorem upperSkewProjection_eq_of_mem [CharZero S] {x : R} (hx : x ∈ V) :
    upperSkewProjection f c x = x := by
  obtain ⟨hupper, hskew⟩ := (mem_upperSkewTensor_iff C e).mp hx
  rw [upperSkewProjection_apply, strictUpperProjection_eq_of_mem f C e he hupper,
    hskew, sub_neg_eq_add, ← two_smul S, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := S)), one_smul]

include C he in
theorem upperSkewProjection_changeCoefficients
    {T : Type uT} [Field T] [Algebra ℚ T] {j : T →ₐ[ℚ] PadicAlgCl p}
    (g : S →ₐ[ℚ] T) (hj : j.comp g = e) (x : R) :
    AlgebraInvolution.changeCoefficients g (upperSkewProjection f c x) =
      upperSkewProjection (g.comp f) c (AlgebraInvolution.changeCoefficients g x) := by
  simp only [upperSkewProjection_apply, Algebra.smul_def, map_mul, map_sub,
    AlgebraInvolution.changeCoefficients_scalar, map_inv₀, map_ofNat,
    AlgebraInvolution.changeCoefficients_involution,
    matrixPositionProjection_changeCoefficients C f he g hj]

open TensorProduct.AlgebraTensorModule

local notation "L" => PadicAlgCl p
local notation "Vgeom" => upperSkewTensor C (AlgHom.id ℚ L)
local notation "Pgeom" => upperSkewProjection (baseEmbedding p) c

omit [Module.Finite ℚ A] in
private theorem cancelBaseChange_coefficients (l : L) (x : R) :
    letI : Algebra S L := e.toRingHom.toAlgebra
    letI : IsScalarTower ℚ S L := IsScalarTower.of_algHom e
    cancelBaseChange ℚ S L L A (l ⊗ₜ[S] x) =
      l • AlgebraInvolution.changeCoefficients e x := by
  let : Algebra S L := e.toRingHom.toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul s a =>
      rw [cancelBaseChange_tmul, AlgebraInvolution.changeCoefficients_tmul,
        TensorProduct.smul_tmul']
      change (e s * l) ⊗ₜ[ℚ] a = (l * e s) ⊗ₜ[ℚ] a
      rw [mul_comm]
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]

include he in
/-- Scalar extension of the strict upper skew space to the geometric field. -/
def upperSkewBaseChange [CharZero S] (hn : 0 < n) :
    letI : Algebra S L := e.toRingHom.toAlgebra
    L ⊗[S] V ≃ₗ[L] Vgeom := by
  letI : Algebra S L := e.toRingHom.toAlgebra
  letI : IsScalarTower ℚ S L := IsScalarTower.of_algHom e
  let cancel := cancelBaseChange ℚ S L L A
  let retract := (upperSkewProjection f c).codRestrict V (upperSkewProjection_mem f C e he hn)
  let i := cancel.toLinearMap ∘ₗ (V).subtype.baseChange L
  let r := retract.baseChange L ∘ₗ cancel.symm.toLinearMap
  have hcoeff (x : R) :
      Pgeom (AlgebraInvolution.changeCoefficients e x) =
        AlgebraInvolution.changeCoefficients e (upperSkewProjection f c x) := by
    simpa only [he] using
      (upperSkewProjection_changeCoefficients f C e he e (AlgHom.id_comp e) x).symm
  have hi : (Pgeom).comp i = i := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro l x
    simp only [i, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul,
      Submodule.subtype_apply, cancel, cancelBaseChange_coefficients, map_smul, hcoeff,
      upperSkewProjection_eq_of_mem f C e he x.2]
  have hir : i.comp r = Pgeom := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro l a
    simp only [i, r, cancel, retract, LinearMap.comp_apply, LinearEquiv.coe_coe,
      cancelBaseChange_symm_tmul, LinearMap.baseChange_tmul, Submodule.subtype_apply,
      LinearMap.codRestrict_apply, cancelBaseChange_coefficients]
    rw [← hcoeff, AlgebraInvolution.changeCoefficients_tmul, map_one, ← map_smul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let toGeom := i.codRestrict Vgeom fun z => by
    have hz : Pgeom (i z) = i z := LinearMap.congr_fun hi z
    rw [← hz]
    exact upperSkewProjection_mem (baseEmbedding p) C (AlgHom.id ℚ L)
      (AlgHom.id_comp _) hn (i z)
  let fromGeom := r.comp (Vgeom).subtype
  refine LinearEquiv.ofLinearMap toGeom fromGeom ?_ ?_
  · apply LinearMap.ext
    intro z
    apply Subtype.ext
    change i (r (z : L ⊗[ℚ] A)) = z
    exact (LinearMap.congr_fun hir z.1).trans
      (upperSkewProjection_eq_of_mem (baseEmbedding p) C (AlgHom.id ℚ L)
        (AlgHom.id_comp _) z.2)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro l x
    change r (i (l ⊗ₜ[S] x)) = l ⊗ₜ[S] x
    simp only [r, i, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.baseChange_tmul]
    have hx : retract ((V).subtype x) = x :=
      Subtype.ext (upperSkewProjection_eq_of_mem f C e he x.2)
    rw [hx]

include he in
theorem upperSkewBaseChange_tmul [CharZero S] (hn : 0 < n) (l : L) (x : V) :
    letI : Algebra S L := e.toRingHom.toAlgebra
    (upperSkewBaseChange f C e he hn (l ⊗ₜ[S] x) : L ⊗[ℚ] A) =
      l • AlgebraInvolution.changeCoefficients e (x : R) := by
  exact cancelBaseChange_coefficients e l (x : R)

end Langlands.Shimura.KottwitzLocal
