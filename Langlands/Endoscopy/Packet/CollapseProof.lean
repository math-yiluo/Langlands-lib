import Langlands.Endoscopy.Packet.Comparison
import Mathlib.Algebra.Module.BigOperators

/-! # The quotient by relations between isomorphic occurrences -/

open scoped Classical
namespace Langlands.Endoscopy.Packet

universe u
variable {ι : Type u} [Fintype ι]

private theorem sum_coords_e (x : A ι) : (∑ i, x i • e i) = x := by
  funext j
  simp [Finset.sum_apply, e]

namespace GoodFamily
variable (F : GoodFamily ι)

theorem collapse_e (i : ι) : F.collapse (e i) = e (F.classOf i) := by
  funext c
  simp [collapse, e, eq_comm]

/-- A class weight contributes once for each occurrence, with its own coefficient. -/
theorem sum_collapse_smul {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M]
    (x : A ι) (v : F.Class → M) :
    ∑ c, F.collapse x c • v c = ∑ i, x i • v (F.classOf i) := by
  rw [← Finset.sum_fiberwise Finset.univ F.classOf (fun i => x i • v (F.classOf i))]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (∑ i with F.classOf i = c, x i) • v c = _
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]

theorem classDet_collapse (x : A ι) : F.classDet (F.collapse x) = F.det x :=
  F.sum_collapse_smul x (fun c => (F.classDim c : ZMod 2))

theorem collapse_z : F.collapse (z ι) = F.classParity := by
  funext c
  simp [collapse, z, classParity, Fintype.card_subtype]

private theorem mkQ_out (i : ι) :
    F.relations.mkQ (e (F.classOf i).out) = F.relations.mkQ (e i) := by
  have h : F.iso.r (F.classOf i).out i := Quotient.exact (F.classOf i).out_eq
  apply sub_eq_zero.mp
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨_, _, h, ?_⟩
  funext j
  simp [sub_eq_add_neg, CharTwo.neg_eq]

end GoodFamily

/-- The class sums identify the reduced quotient, preserving the determinant
and sending the all-ones vector to the multiplicities modulo two. -/
theorem collapse : CollapseStatement.{u} := by
  intro ι _ F
  have hrel : F.relations ≤ LinearMap.ker F.collapse := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, j, hij, rfl⟩
    have he : F.classOf i = F.classOf j := Quotient.sound hij
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, F.collapse_e, F.collapse_e, he]
    funext c
    exact CharTwo.add_self_eq_zero _
  let s : A F.Class → F.Reduced := fun y => ∑ c, y c • F.relations.mkQ (e c.out)
  have hs (x : A ι) : s (F.collapse x) = F.relations.mkQ x := by
    unfold s
    rw [F.sum_collapse_smul]
    simp_rw [F.mkQ_out, ← map_smul, ← map_sum, sum_coords_e]
  have hk : LinearMap.ker F.collapse = F.relations := by
    refine le_antisymm ?_ hrel
    intro x hx
    rw [← Submodule.ker_mkQ F.relations, LinearMap.mem_ker, ← hs,
      LinearMap.mem_ker.mp hx]
    simp [s]
  have hp : F.relations ≤ F.plus := by
    intro x hx
    change F.det x = 0
    rw [← F.classDet_collapse, LinearMap.mem_ker.mp (hrel hx), map_zero]
  let p := F.relations.liftQ F.collapse hrel
  have hl : Function.LeftInverse s p := by
    intro q
    obtain ⟨x, rfl⟩ := F.relations.mkQ_surjective q
    exact hs x
  have hr : Function.RightInverse s p := by
    intro y
    unfold s
    rw [map_sum]
    have h (c : F.Class) : p (F.relations.mkQ (e c.out)) = e c := by
      change F.collapse (e c.out) = e c
      rw [F.collapse_e, show F.classOf c.out = c from c.out_eq]
    simp_rw [map_smul, h, sum_coords_e]
  let E : F.Reduced ≃ₗ[ZMod 2] A F.Class :=
    { p with invFun := s, left_inv := hl, right_inv := hr }
  exact ⟨hp, hk, E, fun _ => rfl, F.classDet_collapse, F.collapse_z⟩

end Langlands.Endoscopy.Packet
