import Langlands.Algebra.ExteriorMonodromyProof
import Langlands.Algebra.ExteriorContractionProof
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! # Contractions for the strict local comparison of support rows -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped TensorProduct

namespace Langlands.Ngo.Nonstandard

variable {F W E M : Type*} [Field F] [AddCommGroup W] [Module F W]
    [AddCommGroup E] [Module F E] [AddCommGroup M] [Module F M]
    [Module (ExteriorAlgebra F W) M] [IsScalarTower F (ExteriorAlgebra F W) M]

private theorem contraction_map (d : Module.Dual F W) (σ : W →ₗ[F] W)
    (fixed : ∀ w, d (σ w) = d w) (a : ExteriorAlgebra F W) :
    CliffordAlgebra.contractLeft d (ExteriorAlgebra.map σ a) =
      ExteriorAlgebra.map σ (CliffordAlgebra.contractLeft d a) := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x v hx =>
    change CliffordAlgebra.contractLeft d (ExteriorAlgebra.map σ (ExteriorAlgebra.ι F v * x)) =
      ExteriorAlgebra.map σ (CliffordAlgebra.contractLeft d (ExteriorAlgebra.ι F v * x))
    rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul,
      CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      ExteriorAlgebra.map_apply_ι, hx, fixed]

/-- In a free presentation of the row over the larger exterior algebra,
contract on the exterior factor and leave the generators unchanged. -/
def capContraction (μ : (ExteriorAlgebra F W ⊗[F] E) ≃ₗ[ExteriorAlgebra F W] M)
    (d : Module.Dual F W) : Module.End F M :=
  let f := μ.restrictScalars F
  f.toLinearMap.comp (((CliffordAlgebra.contractLeft (Q := 0) d).rTensor E).comp
    f.symm.toLinearMap)

variable (μ : (ExteriorAlgebra F W ⊗[F] E) ≃ₗ[ExteriorAlgebra F W] M) (d : Module.Dual F W)

theorem capContraction_tmul (a : ExteriorAlgebra F W) (e : E) :
    capContraction μ d (μ (a ⊗ₜ[F] e)) = μ (CliffordAlgebra.contractLeft d a ⊗ₜ[F] e) := by
  change μ (((CliffordAlgebra.contractLeft d).rTensor E) (μ.symm (μ _))) = _
  rw [μ.symm_apply_apply, LinearMap.rTensor_tmul]

/-- The relation with a cap generator depends only on evaluation of the
covector on that generator. -/
theorem capContraction_generator (w : W) (x : M) :
    capContraction μ d (ExteriorAlgebra.ι F w • x) +
      ExteriorAlgebra.ι F w • capContraction μ d x = d w • x := by
  obtain ⟨t, rfl⟩ := μ.surjective x
  induction t using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, smul_add]
    rw [add_add_add_comm, hx, hy]
  | tmul a e =>
    rw [capContraction_tmul, ← μ.map_smul, TensorProduct.smul_tmul', smul_eq_mul,
      capContraction_tmul, CliffordAlgebra.contractLeft_ι_mul, TensorProduct.sub_tmul,
      ← TensorProduct.smul_tmul', map_sub]
    rw [← smul_eq_mul, ← TensorProduct.smul_tmul', μ.map_smul, sub_add_cancel]
    exact (μ.restrictScalars F).map_smul _ _

/-- A symmetry of the free presentation preserving the covector commutes
with contraction. Only the local symmetries need preserve it. -/
theorem capContraction_commutes (σ : W →ₗ[F] W) (τ : E →ₗ[F] E) (g : M →ₗ[F] M)
    (fixed : ∀ w, d (σ w) = d w)
    (equiv : ∀ t, μ (TensorProduct.map (ExteriorAlgebra.map σ).toLinearMap τ t) = g (μ t))
    (x : M) : capContraction μ d (g x) = g (capContraction μ d x) := by
  obtain ⟨t, rfl⟩ := μ.surjective x
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a e =>
    rw [← equiv, TensorProduct.map_tmul, capContraction_tmul, capContraction_tmul,
      ← equiv, TensorProduct.map_tmul]
    simp only [AlgHom.toLinearMap_apply, contraction_map d σ fixed]

end Langlands.Ngo.Nonstandard
