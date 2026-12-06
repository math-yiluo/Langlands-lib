import Langlands.Shimura.Unitary.HarrisBallDualLeviAction
import Langlands.Shimura.Unitary.HarrisBallPolynomialCompact
import Langlands.Shimura.Unitary.HarrisBallFiniteVectors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Compact irreducibility of the dual ball Levi model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix Langlands.Representation.GLHighestWeight

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)
local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ
local notation "V" => (Fin dim → ℂ)
local notation "E" => EuclideanSpace ℂ (Fin dim)
local notation "ρ" => ballLeviDualHighestWeightMatrix e s k
local notation "τ" => ballLeviDualAction e s k

private def dotDual (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) where
  toFun w :=
    { toFun := fun v => w ⬝ᵥ v
      map_add' := fun v v' => dotProduct_add w v v'
      map_smul' := fun a v => by simp [dotProduct_smul] }
  map_add' w w' := LinearMap.ext fun v => add_dotProduct w w' v
  map_smul' a w := LinearMap.ext fun v => by simp [smul_dotProduct]

private def dotDualEquiv (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] Module.Dual ℂ (Fin n → ℂ) := by
  have h : Function.Injective (dotDual n) := by
    apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun w hw => ?_) bot_le
    change dotDual n w = 0 at hw
    exact (Submodule.mem_bot ℂ).mpr (dotProduct_eq_zero w fun v => LinearMap.congr_fun hw v)
  exact LinearEquiv.ofBijective (dotDual n) ⟨h,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := dotDual n) (by simp)).mp h⟩

private theorem irreducible_dual_matrix_unitary (S : Submodule ℂ V)
    (hS : ∀ g : Mˣ, g.val ∈ Matrix.unitaryGroup (Fin r) ℂ →
      ∀ v ∈ S, (((ρ) (g, 1)).val) *ᵥ v ∈ S) : S = ⊥ ∨ S = ⊤ := by
  let T := S.dualAnnihilator.comap (dotDual dim)
  have hT (g : M) (hg : g ∈ Matrix.unitaryGroup (Fin r) ℂ) (w : V) (hw : w ∈ T) :
      hwEval (fun _ : Unit => e) (fun _ => g) *ᵥ w ∈ T := by
    let u : Mˣ := Unitary.toUnits (⟨g, hg⟩ : Matrix.unitaryGroup (Fin r) ℂ)
    have hu : (u⁻¹ : Mˣ).val ∈ Matrix.unitaryGroup (Fin r) ℂ := Unitary.star_mem hg
    change dotDual dim (hwEval (fun _ : Unit => e) (fun _ => g) *ᵥ w) ∈ S.dualAnnihilator
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    have hz := (Submodule.mem_dualAnnihilator (dotDual dim w)).mp hw _ (hS u⁻¹ hu v hv)
    change w ⬝ᵥ ((ρ) (u⁻¹, 1)).val *ᵥ v = 0 at hz
    rw [ballLeviDualHighestWeightMatrix_val, _root_.one_zpow, Units.val_one, one_mul, inv_inv,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_transpose_mulVec] at hz
    have hh := (mul_eq_zero.mp hz).resolve_left (Units.ne_zero ((Matrix.GeneralLinearGroup.det (u⁻¹ : Mˣ)) ^ s))
    change (hwEval (fun _ : Unit => e) (fun _ => g) *ᵥ w) ⬝ᵥ v = 0
    rw [dotProduct_comm]
    exact hh
  have hmap : T = S.dualAnnihilator.map (dotDualEquiv dim).symm.toLinearMap :=
    Submodule.comap_equiv_eq_map_symm (dotDualEquiv dim) _
  rcases irreducible_hwEval_single_unitary e T hT with hb | ht
  · exact Or.inr (Submodule.dualAnnihilator_eq_bot_iff.mp
      ((Submodule.map_eq_bot_iff (e := (dotDualEquiv dim).symm)).mp (hmap.symm.trans hb)))
  · exact Or.inl (Submodule.dualAnnihilator_eq_top_iff.mp
      ((Submodule.map_eq_top_iff (e := (dotDualEquiv dim).symm)).mp (hmap.symm.trans ht)))

/-- The regular dual highest-weight action is irreducible on the compact stabilizer. -/
theorem isIrreducibleOnStabilizer_ballLeviDualAction : (τ).IsIrreducibleOnStabilizer := by
  intro S hS
  let Q := ballLeviDualUnitaryBasis e s k
  let B : E ≃ₗ[ℂ] V := (WithLp.linearEquiv 2 ℂ V).trans ((Matrix.GeneralLinearGroup.toLin Q).toLinearEquiv.symm)
  let T := S.map B.toLinearMap
  have hB (x : E) : B x = (Q⁻¹ : Nˣ).val *ᵥ x.ofLp := by
    change ((Matrix.GeneralLinearGroup.toLin Q)⁻¹ : LinearMap.GeneralLinearGroup ℂ V).val x.ofLp = _
    rw [← map_inv]
    rfl
  have hT (g : Mˣ) (hg : g.val ∈ Matrix.unitaryGroup (Fin r) ℂ) (v : V) (hv : v ∈ T) :
      ((ρ) (g, 1)).val *ᵥ v ∈ T := by
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
    let a := ballLevi (g : M) ((1 : ℂˣ) : ℂ)
    have ha : a ∈ ballStabilizerSet r :=
      (ballLevi_mem_stabilizerSet_iff _ _).mpr ⟨Unitary.star_mul_self_of_mem hg, by simp⟩
    apply Submodule.mem_map.mpr
    refine ⟨(τ).toFun a x, hS a ha x hx, ?_⟩
    change B ((τ).toFun (ballLevi (g : M) ((1 : ℂˣ) : ℂ)) x) = ((ρ) (g, 1)).val *ᵥ B x
    rw [hB, hB, ballLeviDualAction_apply_block, ballLeviDualOperator_apply, Matrix.ofLp_toEuclideanCLM]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  rcases irreducible_dual_matrix_unitary e s k T hT with h | h
  · exact Or.inl ((Submodule.map_eq_bot_iff (e := B)).mp h)
  · exact Or.inr ((Submodule.map_eq_top_iff (e := B)).mp h)

end Langlands.Shimura
