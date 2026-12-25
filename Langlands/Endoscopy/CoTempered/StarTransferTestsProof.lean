import Langlands.Endoscopy.CoTempered.StarTransferTests

/-! # Finite-dimensional interpolation of ordinary transfer -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet
open scoped Classical
universe u v w b

namespace StarTransferTests
variable {X : Type u} {Y : Type v} {W : Type w}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]
    {F : Module.End ℂ X} {G : Module.End ℂ Y} {J : Module.End ℂ W}
    (A : StarTransferTests.{u,v,w,b} F G J)

private theorem unique {a d : W} (h : ∀ j, A.eval j a = A.eval j d) : a = d := by
  apply sub_eq_zero.mp
  apply A.separates
  intro j
  rw [map_sub, h, sub_self]

private theorem realizes (x : X) (y : Y) : ∃ a : W, ∀ j, A.eval j a = A.pair j x y := by
  obtain ⟨V, hV, hv⟩ := A.interpolate x y
  let K (s : Finset A.R) : Submodule ℂ V :=
    { carrier := {a | ∀ j ∈ s, A.eval j a.val = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := by
        intro a d ha hd j hj
        rw [Submodule.coe_add, map_add, ha j hj, hd j hj, add_zero]
      smul_mem' := by
        intro c a ha j hj
        rw [Submodule.coe_smul_of_tower, map_smul, ha j hj, smul_zero] }
  have hm : ∃ k : ℕ, ∃ s, Module.finrank ℂ (K s) = k := ⟨_, ∅, rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec hm
  obtain ⟨a, ha, he⟩ := hv s
  refine ⟨a, fun j => ?_⟩
  let t := insert j s
  have le : K t ≤ K s := by
    intro v h i hi
    exact h i (Finset.mem_insert_of_mem hi)
  have eq : K t = K s := Submodule.eq_of_le_of_finrank_le le (by
    rw [hs]
    exact Nat.find_min' hm ⟨t, rfl⟩)
  obtain ⟨d, hd, hd'⟩ := hv t
  have hk : (⟨a,ha⟩ : V) - ⟨d,hd⟩ ∈ K t := by
    rw [eq]
    intro i hi
    change A.eval i (a - d) = 0
    rw [map_sub, he i hi, hd' i (Finset.mem_insert_of_mem hi), sub_self]
  have hj := hk j (Finset.mem_insert_self _ _)
  change A.eval j (a-d) = 0 at hj
  rw [map_sub, hd' j (Finset.mem_insert_self _ _), sub_eq_zero] at hj
  exact hj

end StarTransferTests

theorem starTransferTests : StarTransferTestsStatement.{u,v,w,b} := by
  intro X Y W _ _ _ _ _ _ F G J A
  choose f hf using A.realizes
  let T : X →ₗ[ℂ] Y →ₗ[ℂ] W :=
    { toFun := fun x =>
        { toFun := f x
          map_add' := by
            intro y z
            apply A.unique
            intro j
            rw [hf, map_add, map_add, hf, hf]
          map_smul' := by
            intro c y
            apply A.unique
            intro j
            simp only [hf, map_smul, RingHom.id_apply] }
      map_add' := by
        intro x z
        ext y
        change f (x+z) y = f x y + f z y
        apply A.unique
        intro j
        rw [hf, map_add, LinearMap.add_apply, map_add, hf, hf]
      map_smul' := by
        intro c x
        ext y
        change f (c • x) y = c • f x y
        apply A.unique
        intro j
        simp only [hf, map_smul, LinearMap.smul_apply] }
  refine ⟨T, ?_, hf⟩
  intro x y
  apply A.unique
  intro j
  obtain ⟨n, q, c, h, h'⟩ := A.descent j {f x y} {(x,y)}
  change A.eval j (J (f x y)) = A.eval j (f (F x) y + f x (G y))
  rw [map_add, hf, hf, h _ (Finset.mem_singleton_self _), h' (x,y) (Finset.mem_singleton_self _)]
  simp only [hf]

end Langlands.Endoscopy.CoTempered
