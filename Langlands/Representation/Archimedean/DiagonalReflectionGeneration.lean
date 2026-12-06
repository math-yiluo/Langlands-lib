import Langlands.Geometry.Building.DepthZero.GeneralLinear.Transvection
import Langlands.GroupScheme.SpecialLinearRootGroups
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Generation of the complex general linear group by diagonal reflections and scalars -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Geometry.Building.GeneralLinearParahoric

variable {n : ℕ}

local notation "GL" => Matrix.GeneralLinearGroup (Fin n) ℂ
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) ℂ

/-- The diagonal reflection has entry `-1` at `j` and entry `1` elsewhere. -/
def diagonalReflection (j : Fin n) : GL :=
  diagGL fun k => if k = j then (-1 : ℂˣ) else 1

theorem diagonalReflection_coe (j : Fin n) :
    (diagonalReflection j : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun k => if k = j then -1 else 1) := by
  rw [diagonalReflection, coe_diagGL]
  congr 1
  funext k
  split_ifs <;> simp

private theorem transvectionGL_neg {i j : Fin n} (hij : i ≠ j) (c : ℂ) :
    (transvectionGL hij c)⁻¹ = transvectionGL hij (-c) := by
  apply inv_eq_of_mul_eq_one_right
  change Matrix.SpecialLinearGroup.toGL _ * Matrix.SpecialLinearGroup.toGL _ = _
  rw [← map_mul, ← Matrix.SpecialLinearGroup.transvection_add, add_neg_cancel]
  exact transvectionGL_zero hij

private theorem diagonalReflection_conj_transvection {i j : Fin n} (hij : i ≠ j) (a : ℂ) :
    diagonalReflection j * transvectionGL hij a * (diagonalReflection j)⁻¹ =
      transvectionGL hij (-a) := by
  change diagGL _ * transvectionGL hij a * (diagGL _)⁻¹ = _
  rw [diagGL_conj_transvectionGL]
  simp [hij]

private theorem diagonalReflection_inv (j : Fin n) : (diagonalReflection j)⁻¹ = diagonalReflection j := by
  rw [diagonalReflection, coe_diagGL_inv]
  apply congrArg diagGL
  funext i
  simp only [Pi.inv_apply]
  split_ifs <;> simp

/-- The determinant-one subgroup is contained in any subgroup that contains
all conjugates of the coordinate diagonal reflections. -/
theorem specialLinear_le_of_conjugate_diagonalReflections (S : Subgroup GL)
    (hS : ∀ (j : Fin n) (g : GL), g * diagonalReflection j * g⁻¹ ∈ S) :
    (Matrix.GeneralLinearGroup.det : GL →* ℂˣ).ker ≤ S := by
  have hr (j : Fin n) : diagonalReflection j ∈ S := by simpa using hS j (1 : GL)
  have hroot (i j : Fin n) (hij : i ≠ j) (a : ℂ) : transvectionGL hij a ∈ S := by
    let c := -(a / 2)
    let g := transvectionGL hij c
    have h := S.mul_mem (hr j) (hS j g)
    have hconj := diagonalReflection_conj_transvection hij c
    rw [diagonalReflection_inv] at hconj
    rw [← mul_assoc, ← mul_assoc, show diagonalReflection j * g * diagonalReflection j = _ from hconj,
      show g⁻¹ = transvectionGL hij (-c) from transvectionGL_neg hij c] at h
    have hmul :
        transvectionGL hij (-c) * transvectionGL hij (-c) = transvectionGL hij a := by
      change Matrix.SpecialLinearGroup.toGL _ * Matrix.SpecialLinearGroup.toGL _ = _
      rw [← map_mul, ← Matrix.SpecialLinearGroup.transvection_add,
        show -c + -c = a by dsimp [c]; ring]
      rfl
    exact hmul ▸ h
  have hsl : S.comap (Matrix.SpecialLinearGroup.toGL : SL →* GL) = ⊤ :=
    Langlands.GroupScheme.SpecialLinear.Root.eq_top_of_transvections _ hroot
  intro g hg
  let e : SL ≃* (Matrix.GeneralLinearGroup.det : GL →* ℂˣ).ker :=
    Matrix.SpecialLinearGroup.toGLKerEquiv
  let g₀ := e.symm ⟨g, hg⟩
  have hmem : g₀ ∈ S.comap (Matrix.SpecialLinearGroup.toGL : SL →* GL) :=
    hsl.symm ▸ Subgroup.mem_top g₀
  have he : Matrix.SpecialLinearGroup.toGL g₀ = g :=
    congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)
  exact he ▸ hmem

/-- The conjugates of the diagonal reflections together with the scalar
matrices generate the complex general linear group. -/
theorem eq_top_of_conjugate_diagonalReflections_of_scalar (hn : 0 < n) (S : Subgroup GL)
    (hS : ∀ (j : Fin n) (g : GL), g * diagonalReflection j * g⁻¹ ∈ S)
    (hz : ∀ z : ℂˣ, Matrix.GeneralLinearGroup.scalar (Fin n) z ∈ S) : S = ⊤ := by
  apply top_unique
  intro g _
  let δ := Matrix.GeneralLinearGroup.det g
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (δ : ℂ) hn
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hr
    exact δ.ne_zero hr.symm
  let z := Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 r hr₀)
  have hd : Matrix.GeneralLinearGroup.det z = δ := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    exact Units.ext hr
  have hu : z⁻¹ * g ∈ (Matrix.GeneralLinearGroup.det : GL →* ℂˣ).ker := by
    change (Matrix.GeneralLinearGroup.det : GL →* ℂˣ) (z⁻¹ * g) = 1
    rw [map_mul, map_inv, hd]
    exact inv_mul_cancel _
  have h := S.mul_mem (hz (Units.mk0 r hr₀)) (specialLinear_le_of_conjugate_diagonalReflections S hS hu)
  change z * (z⁻¹ * g) ∈ S at h
  rwa [mul_inv_cancel_left] at h

end Langlands.Archimedean
