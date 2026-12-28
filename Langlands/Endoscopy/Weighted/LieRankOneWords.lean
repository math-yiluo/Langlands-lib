import Langlands.Endoscopy.Weighted.LieSplittingRestriction
import Langlands.Endoscopy.Weighted.FoldedComparison
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Rank one products in a restricted splitting -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSplitting
open StableOrbit
open scoped MatrixGroups
set_option maxHeartbeats 900000

variable {Γ S X A K I : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group S] [MulDistribMulAction Γ S] [MulAction Γ X] [MulAction S X] [SMulDistribClass Γ S X]
  {x : MulAction.fixedPoints Γ X} [CommGroup A] [MulDistribMulAction Γ A]
  {p : LieSplitting S x A} [Field K]

/-- Both products in the coordinates of the pinning. The index set may
include all roots, with the normalizer word using only simple ones. -/
structure RankOneWords (p : LieSplitting S x A) (K I : Type*) [Field K] where
  φ : I → SL(2,K) →* S
  v : Γ → List (I × Kˣ)
  w : Γ → List I
  coroot : ∀ σ, MulAut.conj p.g (p.r σ).val =
    ((v σ).map fun a => φ a.1 (FoldedLift.diagonal a.2)).prod
  word : ∀ σ, MulAut.conj p.g (p.n σ) = ((w σ).map fun i => φ i (FoldedLift.reflection K)).prod

namespace RankOneWords
variable [CharZero K] (B : p.RankOneWords K I)

theorem image (φ : SL(2,K) →* S) (x : SL(2,K)) : φ x ∈ commutator S := by
  have h : commutator SL(2,K) = ⊤ := Matrix.SL2.commutator_eq_top
    (a := (2 : K)) (by norm_num) (by norm_num)
  have hm : (commutator SL(2,K)).map φ ≤ commutator S := by
    rw [map_commutator_eq,commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  exact hm (Subgroup.mem_map_of_mem φ (h.symm ▸ Subgroup.mem_top x))

private theorem undo {g b : S} (h : MulAut.conj g b ∈ commutator S) : b ∈ commutator S := by
  have h' := (inferInstance : (commutator S).Normal).conj_mem _ h g⁻¹
  simpa only [MulAut.conj_apply,inv_inv,← mul_assoc,inv_mul_cancel,one_mul,
    mul_assoc b g⁻¹ g,mul_one] using h'

include B in
theorem coroot_mem (σ : Γ) : (p.r σ).val ∈ commutator S := by
  apply undo (g := p.g)
  rw [B.coroot]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact image _ _

include B in
theorem word_mem (σ : Γ) : p.n σ ∈ commutator S := by
  apply undo (g := p.g)
  rw [B.word]
  apply Subgroup.list_prod_mem
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact image _ _

variable {S₀ X₀ : Type*} [Group S₀] [MulDistribMulAction Γ S₀] [MulAction Γ X₀]
  [MulAction S₀ X₀] [SMulDistribClass Γ S₀ X₀] {x₀ : MulAction.fixedPoints Γ X₀}
  (D : p.Restriction S₀ x₀) (h : commutator S ≤ D.ι.range)

/-- Lift the entire rank one homomorphism along the injection. -/
def lift (h : commutator S ≤ D.ι.range) (i : I) : SL(2,K) →* S₀ :=
  (MonoidHom.ofInjective D.inj).symm.toMonoidHom.comp
    ((B.φ i).codRestrict D.ι.range (fun a => h (image _ a)))

theorem lift_apply (i : I) (a : SL(2,K)) : D.ι (B.lift D h i a) = B.φ i a := by
  let v : D.ι.range := ⟨B.φ i a,h (image _ _)⟩
  exact congrArg Subtype.val ((MonoidHom.ofInjective D.inj).apply_symm_apply v)

/-- The original lists of roots, coefficients and simple reflections
work on the smaller group. -/
def restricted (h : commutator S ≤ D.ι.range) : D.splitting.RankOneWords K I where
  φ := B.lift D h
  v := B.v
  w := B.w
  coroot σ := by
    apply D.inj
    change D.ι (MulAut.conj D.g (D.r σ)) = _
    have hc : D.u.val * (p.r σ).val = (p.r σ).val * D.u.val :=
      Restriction.comm (p := p) D.u (p.r σ)
    rw [map_list_prod,List.map_map]
    simp only [Function.comp_def,B.lift_apply,← B.coroot,MulAut.conj_apply,
      map_mul,map_inv,D.pin,D.coroot,mul_inv_rev]
    rw [mul_assoc p.g D.u.val,hc]
    group
  word σ := by
    apply D.inj
    change D.ι (MulAut.conj D.g (D.n σ)) = _
    rw [map_list_prod,List.map_map]
    simp only [Function.comp_def,B.lift_apply,← B.word,MulAut.conj_apply,
      map_mul,map_inv,D.pin,D.word,mul_inv_rev]
    group

end RankOneWords
end Langlands.Endoscopy.Weighted.LieSplitting
