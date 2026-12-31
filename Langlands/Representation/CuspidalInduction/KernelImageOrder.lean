import Langlands.Representation.CuspidalInduction.AbstractPImage

/-! Order of a finite quotient of an extension of a pro-p group.
The image of the kernel accounts for the entire prime-to-p part. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands.Cohomology
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {H : Subgroup G} {p : ℕ} {P A : Type*} [Group P] [Group A] [Finite A]

theorem kernel_image_index (h : IsProPSubgroup p H)
    (q : P →* H) (sur : Function.Surjective q) (f : P →* A) (onto : Function.Surjective f) :
    ∃ k : ℕ, (q.ker.map f).index = p ^ k := by
  have : Fact p.Prime := ⟨h.prime⟩
  let Z := q.ker.map f
  have : Z.Normal := Subgroup.Normal.map inferInstance f onto
  let g := (QuotientGroup.mk' Z).comp f
  have le : q.ker ≤ g.ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr (show f x ∈ Z from ⟨x,hx,rfl⟩)
  let F := q.liftOfSurjective sur ⟨g,le⟩
  have comp (x : P) : F (q x) = g x :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sur) ⟨g,le⟩ x
  have sf : Function.Surjective F := by
    intro a
    obtain ⟨x,rfl⟩ := ((QuotientGroup.mk'_surjective Z).comp onto) a
    exact ⟨q x,comp x⟩
  exact IsPGroup.iff_card.mp (proP_abstract h F sf)

theorem kernel_image_order (h : IsProPSubgroup p H)
    (q : P →* H) (sur : Function.Surjective q) (f : P →* A) (onto : Function.Surjective f) :
    ∃ k : ℕ, Nat.card A = Nat.card (q.ker.map f) * p ^ k ∧
      Nat.card A ∣ Nat.card q.ker * p ^ k := by
  obtain ⟨k,hk⟩ := kernel_image_index h q sur f onto
  have eq : Nat.card A = Nat.card (q.ker.map f) * p ^ k := by
    rw [← hk,Subgroup.card_mul_index]
  exact ⟨k,eq,by rw [eq]; exact Nat.mul_dvd_mul (q.ker.card_map_dvd f) dvd_rfl⟩

end CuspidalInduction.Cover
