import Langlands.Endoscopy.Global.ZDualProof
import Langlands.Group.MatrixPinnedExtensionStatement

/-! # The pinned actions attached to splitting sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Multiplicative Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Data Langlands.Endoscopy.TwistedTransferFactor

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Global.AuxiliaryDualFibre

open ZDual
open Langlands.Group.MatrixTorusExtension (Pinned)

section Pinning

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {J L : MatrixLGroup (Field.absoluteGaloisGroup F)}

private def act (a : Choice F G) (σ : Field.absoluteGaloisGroup F) :
    a.lattice (AlgebraicClosure F) ≃+ a.lattice (AlgebraicClosure F) where
  toFun := torusAction a σ
  invFun := torusAction a σ⁻¹
  map_add' := map_add _
  left_inv x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  right_inv x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl

set_option maxHeartbeats 200000 in
theorem pinned [NumberField F] (N : DualModel F G L) (s : Field.absoluteGaloisGroup F →* ComplexGL L.n)
    (hs : IsSplittingSection N s) : Pinned L.dual s := by
  obtain ⟨_, hm, a, Δ, u, hΔ, hpos, hr, ha⟩ := hs
  obtain ⟨hf, hi⟩ := (a.geometric_isSplitTorus (AlgebraicClosure F)).free_finite_cocharacterLattice
  refine ⟨fun σ => normalizes_dual (L := L) (hm σ), a.lattice (AlgebraicClosure F),
    inferInstance, hi, hf, N.embed a, Δ, u,
    isChart N a, hΔ, hpos, hr, ?_⟩
  intro σ
  refine ⟨act a σ, ?_, (ha σ).1, fun x hx => ((ha σ).2 x hx).2⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ((ha σ).2 x hx).1
  · intro x hx
    exact ⟨(act a σ).symm x, ((ha σ⁻¹).2 x hx).1, (act a σ).apply_symm_apply x⟩

theorem inner_action (i : L.dual →* ComplexGL J.n) (hi : Intertwines L J i)
    (s : Field.absoluteGaloisGroup F →* ComplexGL L.n) (t : Field.absoluteGaloisGroup F →* ComplexGL J.n)
    (hs : ∀ σ, (s σ, σ) ∈ L.group) (ht : ∀ σ, (t σ, σ) ∈ J.group) :
    ∀ σ, ∃ v : L.dual, ∀ x y : L.dual, s σ * x.val * (s σ)⁻¹ = y.val →
      t σ * i x * (t σ)⁻¹ = i (v * y * v⁻¹) := by
  intro σ
  obtain ⟨g, hg, he⟩ := hi σ _ (ht σ)
  refine ⟨⟨_, div_mem_dual (L := L) hg (hs σ)⟩, fun x y h => he x _ ?_⟩
  change g * x.val * g⁻¹ = g * (s σ)⁻¹ * y.val * (g * (s σ)⁻¹)⁻¹
  rw [← h]
  group

end Pinning
end Langlands.Endoscopy.Global.AuxiliaryDualFibre
