import Langlands.BaseChange.GeneralLinearGroupLieDiscriminants
import Langlands.LinearAlgebra.RealFormCharpoly
import Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm
import Batteries.Tactic.OpenPrivate

/-! # The real transverse adjoint determinant on the Harris unitary group -/

noncomputable section

open Langlands.BaseChange Langlands.JacquetLanglands Polynomial
open scoped BigOperators Matrix

set_option autoImplicit false

namespace Langlands.Shimura

open private det_matrix_mulRight from Langlands.BaseChange.GeneralLinearGroupLieDiscriminants

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => HarrisUnitaryLieModel n I d
local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "RF" => harrisUnitaryLieRealForm n I d

/-- Evaluate the unitary matrix family at one real place as an invertible matrix. -/
def harrisUnitaryComponentUnit (g : G) (τ : I) : GeneralLinear n ℂ :=
  Units.map (Pi.evalMonoidHom (fun _ : I => Matrix (Fin n) (Fin n) ℂ) τ) g.val

/-- The real adjoint endomorphism minus the identity. -/
def harrisUnitaryAdjointDefect (g : G) : Module.End ℝ S :=
  harrisUnitaryLieModelAd g - LinearMap.id

theorem harrisUnitaryAdjointDefect_component (g : G) (x : S) (τ : I) :
    ((harrisUnitaryAdjointDefect g x : S) : M) τ =
      adjointDefect (harrisUnitaryComponentUnit g τ) ((x : M) τ) := by
  rw [adjointDefect_apply]
  rfl

private theorem component_mem_ker (g : G) {x : S} (hx : x ∈ (harrisUnitaryAdjointDefect g).ker)
    (τ : I) : (x : M) τ ∈ (adjointDefect (harrisUnitaryComponentUnit g τ)).ker := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← harrisUnitaryAdjointDefect_component, hx]
  rfl

private theorem component_mem_range (g : G) {x : S} (hx : x ∈ (harrisUnitaryAdjointDefect g).range)
    (τ : I) : (x : M) τ ∈ (adjointDefect (harrisUnitaryComponentUnit g τ)).range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(y : M) τ, (harrisUnitaryAdjointDefect_component g y τ).symm⟩

/-- For a placewise regular element the real centralizer and the adjoint
defect image give complementary subspaces. -/
theorem isCompl_ker_range_harrisUnitaryAdjointDefect (g : G)
    (hg : ∀ τ, IsRegularSemisimple (harrisUnitaryComponentUnit g τ)) :
    IsCompl (harrisUnitaryAdjointDefect g).ker (harrisUnitaryAdjointDefect g).range := by
  let D := harrisUnitaryAdjointDefect g
  have hdis : Disjoint D.ker D.range := by
    rw [disjoint_iff]
    apply bot_unique
    intro x hx
    have hzero (τ : I) : (x : M) τ = 0 := by
      have h := (isCompl_ker_range_adjointDefect _ (hg τ)).disjoint
      exact h.le_bot ⟨component_mem_ker g hx.1 τ, component_mem_range g hx.2 τ⟩
    rw [Submodule.mem_bot]
    exact Subtype.ext (funext hzero)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq D.ker D.range
  rw [disjoint_iff.mp hdis, finrank_bot, add_zero,
    add_comm (Module.finrank ℝ D.ker), D.finrank_range_add_finrank_ker] at hdim
  exact ⟨hdis, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hdim)⟩

private theorem det_realForm (T : Module.End ℝ S) (A : Module.End ℂ L)
    (h : ∀ x, A ((RF).incl x) = (RF).incl (T x)) :
    (T.det : ℂ) = A.det := by
  let : FiniteDimensional ℂ L := inferInstanceAs (FiniteDimensional ℂ M)
  have hneg (x : S) : (-A) ((RF).incl x) = (RF).incl ((-T) x) := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, h, map_neg]
  have hchar := (RF).charpolyOfRealForm (-T) (-A) hneg
  have hcoeff := congrArg (fun p : ℂ[X] => p.coeff 0) hchar
  change ((-A).charpoly).coeff 0 = (((-T).charpoly).map (algebraMap ℝ ℂ)).coeff 0 at hcoeff
  rw [coeff_map] at hcoeff
  change (algebraMap ℝ ℂ T.det) = A.det
  simpa only [coeff_zero_eq_eval_zero, LinearMap.eval_charpoly, map_zero, zero_sub, neg_neg]
    using hcoeff.symm

private theorem det_matrix_mulLeft (A : Matrix (Fin n) (Fin n) ℂ) :
    (LinearMap.mulLeft ℂ A).det = A.det ^ n := by
  let e := Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ
  have h : LinearMap.mulLeft ℂ A = e.conj (LinearMap.mulRight ℂ Aᵀ) := by
    apply LinearMap.ext
    intro X
    change A * X = (Xᵀ * Aᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  rw [h, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
    det_matrix_mulRight, Matrix.det_transpose]

private theorem det_linearAdjoint (a : GeneralLinear n ℂ) : (linearAdjoint a).det = 1 := by
  have h : a.val.det * (a⁻¹ : GeneralLinear n ℂ).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [linearAdjoint, LinearMap.det_comp, det_matrix_mulLeft, det_matrix_mulRight,
    ← mul_pow, h, one_pow]

/-- Real adjoint conjugation preserves the determinant volume of the Lie model. -/
theorem harrisUnitaryLieModelAd_det (g : G) : (harrisUnitaryLieModelAd g).det = 1 := by
  let A : Module.End ℂ L :=
    LinearMap.pi fun τ => (linearAdjoint (harrisUnitaryComponentUnit g τ)).comp (LinearMap.proj τ)
  have h (x : S) : A ((RF).incl x) = (RF).incl (harrisUnitaryLieModelAd g x) := by
    apply HarrisUnitaryLieAlgebra.ext
    funext τ
    change linearAdjoint (harrisUnitaryComponentUnit g τ) ((x : M) τ) = _
    rw [linearAdjoint_apply]
    rfl
  have hreal := det_realForm (harrisUnitaryLieModelAd g) A h
  have hc : A.det = 1 := by
    change (LinearMap.pi fun τ =>
      (linearAdjoint (harrisUnitaryComponentUnit g τ)).comp (LinearMap.proj τ)).det = 1
    rw [LinearMap.det_pi]
    exact Finset.prod_eq_one fun τ _ => det_linearAdjoint (harrisUnitaryComponentUnit g τ)
  rw [hc, ← Complex.ofReal_one] at hreal
  exact Complex.ofReal_injective hreal

private theorem projection_component (g : G)
    (h : IsCompl (harrisUnitaryAdjointDefect g).ker (harrisUnitaryAdjointDefect g).range)
    (hg : ∀ τ, IsRegularSemisimple (harrisUnitaryComponentUnit g τ)) (x : S) (τ : I) :
    ((harrisUnitaryAdjointDefect g).ker.projection (harrisUnitaryAdjointDefect g).range h x : M) τ =
      (adjointDefect (harrisUnitaryComponentUnit g τ)).ker.projection
        (adjointDefect (harrisUnitaryComponentUnit g τ)).range
        (isCompl_ker_range_adjointDefect _ (hg τ)) ((x : M) τ) := by
  let D := harrisUnitaryAdjointDefect g
  let e := Submodule.prodEquivOfIsCompl D.ker D.range h
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective x
  have ha := component_mem_ker g a.property τ
  have hb := component_mem_range g b.property τ
  change ((D.ker.projection D.range h (a.val + b.val) : S) : M) τ = _
  rw [map_add, Submodule.projection_apply_left, Submodule.projection_apply_right, add_zero]
  let Dτ := adjointDefect (harrisUnitaryComponentUnit g τ)
  let aτ : Dτ.ker := ⟨(a.val : M) τ, ha⟩
  let bτ : Dτ.range := ⟨(b.val : M) τ, hb⟩
  change aτ.val = Dτ.ker.projection Dτ.range (isCompl_ker_range_adjointDefect _ (hg τ))
    (aτ.val + bτ.val)
  rw [map_add, Submodule.projection_apply_left, Submodule.projection_apply_right, add_zero]

/-- The determinant with the identity in the real Cartan direction and the
negative adjoint defect in the transverse direction extends to the product
of the usual complex matrix Weyl discriminants. -/
def HarrisWeylDeterminantStatement : Prop :=
  ∀ (g : G) (hg : ∀ τ, IsRegularSemisimple (harrisUnitaryComponentUnit g τ)),
    let D := harrisUnitaryAdjointDefect g
    let P := D.ker.projection D.range (isCompl_ker_range_harrisUnitaryAdjointDefect g hg)
    ((P - D).det : ℂ) = ∏ τ, weylDiscriminant (harrisUnitaryComponentUnit g τ)

theorem harrisWeylDeterminant : HarrisWeylDeterminantStatement (n := n) (I := I) (d := d) := by
  intro g hg
  let D := harrisUnitaryAdjointDefect g
  let h := isCompl_ker_range_harrisUnitaryAdjointDefect g hg
  let P := D.ker.projection D.range h
  let Dτ (τ : I) := adjointDefect (harrisUnitaryComponentUnit g τ)
  let Pτ (τ : I) := (Dτ τ).ker.projection (Dτ τ).range
    (isCompl_ker_range_adjointDefect _ (hg τ))
  let A : Module.End ℂ L := LinearMap.pi (fun τ => (Pτ τ - Dτ τ).comp (LinearMap.proj τ))
  have hcomm (x : S) : A ((RF).incl x) = (RF).incl ((P - D) x) := by
    apply HarrisUnitaryLieAlgebra.ext
    funext τ
    change Pτ τ ((x : M) τ) - Dτ τ ((x : M) τ) =
      (((P x - D x : S) : M) τ)
    rw [Submodule.coe_sub, Pi.sub_apply, harrisUnitaryAdjointDefect_component,
      projection_component g h hg]
  change ((P - D).det : ℂ) = _
  rw [det_realForm _ A hcomm]
  change (LinearMap.pi (fun τ => (Pτ τ - Dτ τ).comp (LinearMap.proj τ))).det = _
  rw [LinearMap.det_pi]
  exact Finset.prod_congr rfl fun τ _ => (det_ordinaryWeylDifferential _ (hg τ)).2

end Langlands.Shimura
