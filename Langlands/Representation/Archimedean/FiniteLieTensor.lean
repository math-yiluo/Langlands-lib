import Langlands.Algebra.RankOneEnvelopingGeneration
import Langlands.Representation.Archimedean.BGChaseReps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! # Tensoring with finite-dimensional coefficient representations -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.Algebra.UniversalEnveloping Langlands.Archimedean.BGChase UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {W E : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]

section Calculus

variable [FiniteDimensional ℂ E]

private theorem scalar_bilinear_eq_sum (B : E →ₗ[ℂ] W →ₗ[ℂ] ℂ) (e : E) (w : W) :
    B e w = ∑ i, (Module.finBasis ℂ E).coord i e * B (Module.finBasis ℂ E i) w := by
  conv_lhs => rw [← (Module.finBasis ℂ E).sum_repr e]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Module.Basis.coord_apply]

/-- Continuity of a scalar bilinear pairing follows from continuity of
matrix coefficients when one argument takes values in a finite-dimensional space. -/
theorem continuous_scalar_bilinear {X : Type*} [TopologicalSpace X]
    (B : E →ₗ[ℂ] W →ₗ[ℂ] ℂ) {e : X → E} {w : X → W}
    (he : ∀ ℓ : E →ₗ[ℂ] ℂ, Continuous fun x => ℓ (e x))
    (hw : ∀ ℓ : W →ₗ[ℂ] ℂ, Continuous fun x => ℓ (w x)) :
    Continuous fun x => B (e x) (w x) := by
  rw [show (fun x => B (e x) (w x)) = fun x =>
    ∑ i, (Module.finBasis ℂ E).coord i (e x) * B (Module.finBasis ℂ E i) (w x) from
      funext fun x => scalar_bilinear_eq_sum B (e x) (w x)]
  exact continuous_finsetSum _ fun i _ =>
    (he ((Module.finBasis ℂ E).coord i)).mul (hw (B (Module.finBasis ℂ E i)))

/-- The product rule for scalar coefficients of a bilinear pairing,
with derivatives tested against linear functionals. -/
theorem hasDerivAt_scalar_bilinear (B : E →ₗ[ℂ] W →ₗ[ℂ] ℂ)
    {e : ℝ → E} {w : ℝ → W} {e' : E} {w' : W} {t : ℝ}
    (he : ∀ ℓ : E →ₗ[ℂ] ℂ, HasDerivAt (fun s => ℓ (e s)) (ℓ e') t)
    (hw : ∀ ℓ : W →ₗ[ℂ] ℂ, HasDerivAt (fun s => ℓ (w s)) (ℓ w') t) :
    HasDerivAt (fun s => B (e s) (w s)) (B e' (w t) + B (e t) w') t := by
  let b := Module.finBasis ℂ E
  rw [show (fun s => B (e s) (w s)) = fun s => ∑ i, b.coord i (e s) * B (b i) (w s) from
      funext fun s => scalar_bilinear_eq_sum B (e s) (w s),
    scalar_bilinear_eq_sum B e' (w t), scalar_bilinear_eq_sum B (e t) w']
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (he (b.coord i)).mul (hw (B (b i)))

end Calculus

section Generation

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ E]

local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- Tensoring a finitely generated enveloping module with a
finite-dimensional Lie representation preserves finite generation. -/
theorem moduleFinite_tensorLie (π : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (τ : g →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hπ : letI := representationModule π; Module.Finite (U g) W) :
    letI := representationModule (tensorLie π τ); Module.Finite (U g) (W ⊗[ℂ] E) := by
  classical
  let := representationModule π
  let := representationModule (tensorLie π τ)
  let : IsScalarTower ℂ (U g) (W ⊗[ℂ] E) :=
    IsScalarTower.of_algebraMap_smul fun c w => by
      change lift ℂ (tensorLie π τ) (algebraMap ℂ (U g) c) w = _
      rw [AlgHom.commutes]
      rfl
  obtain ⟨B, hB⟩ := hπ.fg_top
  let b := Module.finBasis ℂ E
  let H : Finset (W ⊗[ℂ] E) :=
    (B ×ˢ (Finset.univ : Finset (Fin (Module.finrank ℂ E)))).image
      (fun p => p.1 ⊗ₜ[ℂ] b p.2)
  let S := Submodule.span (U g) (H : Set (W ⊗[ℂ] E))
  let T : Submodule ℂ W :=
    ⨅ e : E, (S.restrictScalars ℂ).comap ((TensorProduct.mk ℂ W E).flip e)
  have hT (w : W) : w ∈ T ↔ ∀ e : E, w ⊗ₜ[ℂ] e ∈ S := by
    change w ∈ (⨅ e : E, (S.restrictScalars ℂ).comap ((TensorProduct.mk ℂ W E).flip e)) ↔ _
    rw [Submodule.mem_iInf]
    rfl
  have hstab (X : g) (w : W) (hw : w ∈ T) : π X w ∈ T := by
    rw [hT] at hw ⊢
    intro e
    have h := S.smul_mem (ι ℂ X) (hw e)
    change lift ℂ (tensorLie π τ) (ι ℂ X) (w ⊗ₜ[ℂ] e) ∈ S at h
    rw [lift_ι_apply, tensorLie_tmul] at h
    exact (S.add_mem_iff_left (hw (τ X e))).mp h
  let T' : Submodule (U g) W := representationSubmodule π T hstab
  have hBT : Submodule.span (U g) (B : Set W) ≤ T' := by
    apply Submodule.span_le.mpr
    intro w hw
    change w ∈ T
    rw [hT]
    intro e
    rw [congrArg (fun e => w ⊗ₜ[ℂ] e) (b.sum_repr e).symm, TensorProduct.tmul_sum]
    apply Submodule.sum_mem
    intro i _
    rw [TensorProduct.tmul_smul]
    apply (S.restrictScalars ℂ).smul_mem
    apply Submodule.subset_span
    exact Finset.mem_image.mpr ⟨(w, i), Finset.mem_product.mpr ⟨hw, Finset.mem_univ _⟩, rfl⟩
  rw [hB, top_le_iff] at hBT
  have hS (w : W) (e : E) : w ⊗ₜ[ℂ] e ∈ S :=
    (hT w).mp (show w ∈ T' from hBT ▸ Submodule.mem_top) e
  have htop : S = ⊤ := by
    apply eq_top_iff.mpr
    intro p hp
    clear hp
    induction p using TensorProduct.inductionOn with
    | tmul w e => exact hS w e
    | add p p' hp hp' => exact S.add_mem hp hp'
  exact ⟨⟨H, htop⟩⟩

end Generation

end Langlands.Archimedean
