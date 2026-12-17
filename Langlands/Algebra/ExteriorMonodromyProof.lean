import Langlands.Algebra.ExteriorMonodromy
import Langlands.Algebra.AugmentationFreeProof
import Langlands.Algebra.GradedAugmentationProof
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # From generator compatibility to equivariant homogeneous freeness -/

namespace Langlands.Algebra

open scoped TensorProduct

universe u v w z

namespace ExteriorMonodromy

variable (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]

private def D (i : ℤ) : Submodule F (ExteriorAlgebra F V) :=
  if i ≤ 0 then ⋀[F]^(-i).toNat V else ⊥

private theorem D_neg (n : ℕ) : D F V (-n) = ⋀[F]^n V := by
  simp [D]

private theorem D_pos (i : ℤ) (hi : 0 < i) : D F V i = ⊥ :=
  ite_eq_right (not_le.mpr hi)

private theorem D_zero : D F V 0 = 1 := by
  simpa using (D_neg F V 0).trans (pow_zero _)

private theorem bounded [Module.Finite F V] : ∃ d : ℤ, ∀ i < d, D F V i = ⊥ := by
  refine ⟨-(Module.finrank F V : ℤ), fun i hi => ?_⟩
  rw [D, ite_eq_left (by omega), ← Submodule.finrank_eq_zero, exteriorPower.finrank_eq]
  exact Nat.choose_eq_zero_of_lt (by omega)

private theorem internal : DirectSum.IsInternal (D F V) := by
  let P := fun n : ℕ => ⋀[F]^n V
  have hP := DirectSum.Decomposition.isInternal P
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · intro i
    by_cases hi : i ≤ 0
    · rw [D, ite_eq_left hi]
      refine (hP.submodule_iSupIndep (-i).toNat).mono_right (iSup₂_le fun j hj => ?_)
      by_cases h : j ≤ 0
      · rw [D, ite_eq_left h]
        exact le_iSup₂_of_le (-j).toNat (by omega) le_rfl
      · rw [D_pos F V j (by omega)]
        exact bot_le
    · rw [D_pos F V i (by omega)]
      exact disjoint_bot_left
  · apply top_unique
    rw [← hP.submodule_iSup_eq_top]
    exact iSup_le fun n => le_iSup_of_le (-(n : ℤ)) (D_neg F V n).ge

private noncomputable instance grading : GradedAlgebra (D F V) := by
  letI : DirectSum.Decomposition (D F V) := (internal F V).chooseDecomposition
  letI : SetLike.GradedMonoid (D F V) := {
    one_mem := by rw [D_zero]; exact Submodule.one_le.mp le_rfl
    mul_mem := by
      intro i j a b ha hb
      by_cases hi : i ≤ 0
      · by_cases hj : j ≤ 0
        · rw [D, ite_eq_left hi] at ha
          rw [D, ite_eq_left hj] at hb
          rw [D, ite_eq_left (by omega), show (-(i+j)).toNat = (-i).toNat + (-j).toNat by omega]
          exact SetLike.mul_mem_graded ha hb
        · rw [D_pos F V j (by omega), Submodule.mem_bot] at hb
          rw [hb, mul_zero]
          exact Submodule.zero_mem _
      · rw [D_pos F V i (by omega), Submodule.mem_bot] at ha
        rw [ha, zero_mul]
        exact Submodule.zero_mem _ }
  exact GradedRing.mk

variable {F V} {G : Type z} [Group G] (τ : Representation F G V)

private theorem map_pair (g h : G) :
    (ExteriorAlgebra.map (τ g)).comp (ExteriorAlgebra.map (τ h)) =
      ExteriorAlgebra.map (τ (g * h)) := by
  rw [ExteriorAlgebra.map_comp_map, map_mul]
  rfl

private noncomputable def action : G →* (ExteriorAlgebra F V ≃ₐ[F] ExteriorAlgebra F V) where
  toFun g := AlgEquiv.ofAlgHom (ExteriorAlgebra.map (τ g)) (ExteriorAlgebra.map (τ g⁻¹))
    (by rw [map_pair, mul_inv_cancel, map_one]; exact ExteriorAlgebra.map_id)
    (by rw [map_pair, inv_mul_cancel, map_one]; exact ExteriorAlgebra.map_id)
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change ExteriorAlgebra.map (τ 1) x = x
    rw [map_one]
    exact DFunLike.congr_fun ExteriorAlgebra.map_id x
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    exact DFunLike.congr_fun (map_pair τ g h).symm x

private theorem stable (g : G) (i : ℤ) (a : ExteriorAlgebra F V) (ha : a ∈ D F V i) :
    action τ g a ∈ D F V i := by
  by_cases hi : i ≤ 0
  · rw [D, ite_eq_left hi] at ha ⊢
    change ExteriorAlgebra.map (τ g) a ∈ _
    have h := (exteriorPower.map (-i).toNat (τ g) ⟨a, ha⟩).property
    rw [exteriorPower.coe_map] at h
    exact h
  · rw [D_pos F V i (by omega), Submodule.mem_bot] at ha
    rw [ha, map_zero]
    exact Submodule.zero_mem _

variable {M : Type w} [AddCommGroup M] [Module F M]
  [Module (ExteriorAlgebra F V) M] [IsScalarTower F (ExteriorAlgebra F V) M]

private theorem graded (B : ℤ → Submodule F M)
    (h : ∀ (v : V) k x, x ∈ B k → ExteriorAlgebra.ι F v • x ∈ B (k - 1)) (i k : ℤ) :
    D F V i • B k ≤ B (i + k) := by
  refine Submodule.smul_le.mpr ?_
  intro a ha x hx
  by_cases hi : i ≤ 0
  · rw [D, ite_eq_left hi] at ha
    rw [show i + k = k - ((-i).toNat : ℤ) by omega]
    refine Submodule.pow_induction_on_left' (LinearMap.range (ExteriorAlgebra.ι F (M := V)))
      (C := fun n b _ => b • x ∈ B (k - n)) ?_ ?_ ?_ ha
    · intro r
      rw [IsScalarTower.algebraMap_smul, Nat.cast_zero, sub_zero]
      exact (B k).smul_mem r hx
    · intro b c n _ _ hb hc
      rw [add_smul]
      exact (B _).add_mem hb hc
    · rintro _ ⟨v, rfl⟩ n b _ hb
      rw [mul_smul, Nat.cast_succ, ← sub_sub]
      exact h v _ _ hb
  · rw [D_pos F V i (by omega), Submodule.mem_bot] at ha
    rw [ha, zero_smul]
    exact (B _).zero_mem

private theorem equivariant (ρ : Representation F G M)
    (h : ∀ (g : G) (v : V) x,
      ρ g (ExteriorAlgebra.ι F v • x) = ExteriorAlgebra.ι F (τ g v) • ρ g x)
    (g : G) (a : ExteriorAlgebra F V) :
    ∀ x, ρ g (a • x) = action τ g a • ρ g x := by
  change ∀ x, ρ g (a • x) = ExteriorAlgebra.map (τ g) a • ρ g x
  induction a using ExteriorAlgebra.induction with
  | algebraMap r =>
    intro x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, map_smul]
  | ι v =>
    intro x
    rw [ExteriorAlgebra.map_apply_ι, h]
  | mul a b ha hb =>
    intro x
    rw [mul_smul, ha, hb, map_mul, mul_smul]
  | add a b ha hb =>
    intro x
    rw [add_smul, map_add, ha, hb, map_add, add_smul]

omit [Module (ExteriorAlgebra F V) M] [IsScalarTower F (ExteriorAlgebra F V) M] in
private theorem tensor_degree (B : ℤ → Submodule F M) (E : Submodule F M) (k : ℤ) :
    Submodule.span F {t | ∃ (p : ℕ) (j : ℤ) (a : ⋀[F]^p V) (x : E),
      j - p = k ∧ (x : M) ∈ B j ∧ t = a.val ⊗ₜ[F] x} =
    Submodule.span F {t | ∃ (i j : ℤ) (a : ExteriorAlgebra F V) (x : E),
      i + j = k ∧ a ∈ D F V i ∧ (x : M) ∈ B j ∧ t = a ⊗ₜ[F] x} := by
  apply le_antisymm <;> refine Submodule.span_le.mpr ?_
  · rintro _ ⟨p, j, a, x, h, hx, rfl⟩
    exact Submodule.subset_span ⟨-p, j, a, x, by omega, by rw [D_neg]; exact a.property, hx, rfl⟩
  · rintro _ ⟨i, j, a, x, h, ha, hx, rfl⟩
    by_cases hi : i ≤ 0
    · rw [D, ite_eq_left hi] at ha
      exact Submodule.subset_span ⟨(-i).toNat, j, ⟨a, ha⟩, x, by omega, hx, rfl⟩
    · rw [D_pos F V i (by omega), Submodule.mem_bot] at ha
      rw [ha, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _

end ExteriorMonodromy

open ExteriorMonodromy in
/-- Homogeneous equivariant generators for the action of an exterior algebra. -/
theorem exteriorMonodromy : ExteriorMonodromyStatement.{u,v,w,z} := by
  intro F _ V _ _ _ A M _ _ _ _ _ G _ τ ρ ℳ _ hss hm hρ
  obtain ⟨ε, E, _, hn, he, hc, hcompat⟩ :=
    gradedAugmentation F A (D F V) M G (action τ) ρ ℳ
      (D_zero F V) (D_pos F V) (bounded F V)
      (graded (fun k => (ℳ k).toSubmodule) hm) (stable τ) (equivariant τ ρ hρ) hss
  obtain ⟨μ, hμ⟩ := augmentationFree F A ε M E.toSubmodule hn hc
  obtain ⟨hg, hdeg⟩ := hcompat μ.toLinearMap hμ
  refine ⟨E, μ, he, hμ, hg, fun k => ?_⟩
  have hr : (μ.toLinearMap.restrictScalars F).range = ⊤ := LinearMap.range_eq_top.mpr μ.surjective
  rw [tensor_degree (V := V) (fun j => (ℳ j).toSubmodule) E.toSubmodule k, hdeg, hr, inf_top_eq]

end Langlands.Algebra
