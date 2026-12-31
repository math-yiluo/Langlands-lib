import Langlands.Representation.CuspidalInduction.LeftFunctions

/-! Reconstruction by finitely many translates of the induction unit.
The sum has at most one nonzero value at each point. -/
noncomputable section
namespace CuspidalInduction.LeftModel
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Langlands.Induction
variable {G W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup W] [Module κ W] (H : Subgroup G) (ho : IsOpen (H : Set G))
    (σ : Representation κ H W)

variable (sm : IsSmooth σ)
open Classical in
def piece (f : space H σ) (t : G ⧸ H) : CompactFunctions H σ :=
  compactInduced H σ t.out (unitFunction H ho σ sm (f.val t.out))

open Classical in
theorem piece_apply (f : space H σ) (t : G ⧸ H) (x : G) :
    (invert H ho σ (piece H ho σ sm f t)).val x =
      if (QuotientGroup.mk x : G ⧸ H) = t then f.val x else 0 := by
  change eval H σ (piece H ho σ sm f t).val x⁻¹ = _
  rw [piece,eval_compactInduced,eval_unitFunction]
  have e : (QuotientGroup.mk x : G ⧸ H) = t ↔ x⁻¹ * t.out ∈ H :=
    (show (QuotientGroup.mk x : G ⧸ H) = t ↔ QuotientGroup.mk x = QuotientGroup.mk t.out
      by rw [show (QuotientGroup.mk t.out : G ⧸ H) = t from Quotient.out_eq t]).trans QuotientGroup.eq
  by_cases hx : x⁻¹ * t.out ∈ H
  · rw [dite_eq_left hx,ite_eq_left (e.mpr hx)]
    let k : H := ⟨_,hx⟩
    have a := f.property.1 t.out k⁻¹
    rw [inv_inv,Subgroup.coe_inv,show k.val = x⁻¹ * t.out from rfl,mul_inv_rev,inv_inv,
      mul_inv_cancel_left] at a
    exact a.symm
  rw [dite_eq_right hx,ite_eq_right (mt e.mp hx)]

include sm in
theorem invert_surjective : Function.Surjective (invert H ho σ) := by
  classical
  intro f
  let S := f.property.2.toFinset
  refine ⟨∑ t ∈ S, piece H ho σ sm f t,?_⟩
  rw [map_sum]
  apply Subtype.ext
  ext x
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp only [piece_apply,Finset.sum_ite_eq]
  split
  · rfl
  next hx =>
    by_contra h
    exact hx (f.property.2.mem_toFinset.mpr ⟨x,Ne.symm h,rfl⟩)

def equivalence : CompactFunctions H σ ≃ₗ[κ] space H σ :=
  LinearEquiv.ofBijective (invert H ho σ)
    ⟨invert_injective H ho σ,invert_surjective H ho σ sm⟩

end CuspidalInduction.LeftModel
