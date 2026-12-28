import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegroup
import Langlands.Endoscopy.GenericIntertwining.ClassicalFoldProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof

/-! # Projecting folded labels to nonzero weights along a relative Weyl path -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalFold

open ClassicalTits LiftScalar ClassicalWeight
open scoped Classical Pointwise

variable {k : Kind} {n : ℕ} {L M N : Levi k n} {a b : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)}

private def positiveRep (L : Levi k n) (z : Lattice n) : Lattice n :=
  if h : z ∈ labels L then (Finset.mem_image.mp h).choose else 0

/-- Choose one absolute coroot for each positive folded label, and its
negative for the opposite label. This counts a coincident label only once. -/
def signedRep (L : Levi k n) (z : Lattice n) : Lattice n :=
  if z ∈ labels L then positiveRep L z else -positiveRep L (-z)

private theorem positiveRep_spec {z : Lattice n} (h : z ∈ labels L) :
    positiveRep L z ∈ positive k n ∧ fold L (positiveRep L z) = z := by
  rw [positiveRep, dite_eq_left h]
  exact (Finset.mem_image.mp h).choose_spec

theorem signedRep_neg (hL : L.Standard) {z : Lattice n} (hz : z ∈ labels L ∪ -labels L) :
    signedRep L (-z) = -signedRep L z := by
  by_cases h : z ∈ labels L
  · have hn : -z ∉ labels L := fun he => Finset.disjoint_left.mp (ClassicalFold.disjoint hL) h
      (Finset.mem_neg'.mpr he)
    simp [signedRep, h, hn]
  · have hn := Finset.mem_neg'.mp ((Finset.mem_union.mp hz).resolve_left h)
    simp [signedRep, h, hn]

theorem signedRep_spec {z : Lattice n} (hz : z ∈ labels L ∪ -labels L) :
    signedRep L z ∈ positive k n ∪ -positive k n ∧ fold L (signedRep L z) = z := by
  unfold signedRep
  split
  · rename_i h
    obtain ⟨hα, he⟩ := positiveRep_spec h
    exact ⟨Finset.mem_union_left _ hα, he⟩
  · rename_i h
    obtain ⟨hα, he⟩ := positiveRep_spec (Finset.mem_neg'.mp ((Finset.mem_union.mp hz).resolve_left h))
    refine ⟨Finset.mem_union_right _ (Finset.mem_neg.mpr ⟨_, hα, rfl⟩), ?_⟩
    rw [fold_neg, he, neg_neg]

private theorem weight_sign (hL : L.Standard) {α : Lattice n}
    (hα : α ∈ positive k n ∪ -positive k n) (hne : restrict L α ≠ 0) :
    restrict L α ∈ positiveWeights L ↔ α ∈ positive k n := by
  refine ⟨fun h => ?_, fun hp => Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hp⟩⟩
  rcases Finset.mem_union.mp hα with hp | hn
  · exact hp
  have hm : -(restrict L α) ∈ positiveWeights L := by
    rw [← map_neg]
    exact Finset.mem_erase.mpr ⟨by rwa [map_neg, neg_ne_zero],
      Finset.mem_image_of_mem _ (Finset.mem_neg'.mp hn)⟩
  exact False.elim (Finset.disjoint_left.mp (ClassicalWeight.disjoint hL) h (Finset.mem_neg'.mpr hm))

private theorem same_sign (hL : L.Standard) (ha : L.Relative M a) {α : Lattice n}
    (hα : α ∈ positive k n ∪ -positive k n) (hz : restrict L α = 0) :
    α ∈ positive k n ↔ a.act α ∈ positive k n := by
  refine ⟨fun hp => based hL ha α hp hz, fun hp => ?_⟩
  rcases Finset.mem_union.mp hα with h | h
  · exact h
  have hn := based hL ha (-α) (Finset.mem_neg'.mp h) (by rw [map_neg, hz, neg_zero])
  rw [map_neg] at hn
  exact False.elim (Coroot.neg_not_pos hp hn)

private theorem nonzero_step {u : Weight n →+ Weight n} (hu : Transport L M a u)
    {α : Lattice n} (hne : restrict L α ≠ 0) : restrict M (a.act α) ≠ 0 := by
  rw [hu.comm]
  intro h
  apply hne
  funext y
  rw [← hu.eval (restrict L α) y, h]
  rfl

/-- Transport folded lambda factors to the weight path. Labels supported
inside the Levi have zero image and constant sign, even along the second step. -/
def Realizes.projection (hT : Realizes L M N a b A T)
    (hP : ClassicalWeight.Realizes L M N a b P x c)
    (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
    (ha : L.Relative M a) (hb : M.Relative N b) : T.Projection P where
  idx z := restrict L (signedRep L z)
  neg z hz := by
    rw [Path.support, hT.rel₁] at hz
    rw [signedRep_neg hL hz, map_neg]
  signs z hz := by
    rw [Path.support, hT.rel₁] at hz
    obtain ⟨hα, he⟩ := signedRep_spec hz
    let α := signedRep L z
    have h₁ : α ∈ A.P₁ ∪ -A.P₁ := by rw [hT.abs₁]; exact hα
    have h₂ := A.maps₁ _ h₁
    have h₃ := A.maps₂ _ h₂
    rw [hT.abs₂, hT.act₁] at h₂
    rw [hT.abs₃, hT.act₁, hT.act₂] at h₃
    change fold L α = z at he
    change α ∈ positive k n ∪ -positive k n at hα
    have e₁ : z ∈ T.P₁ ↔ α ∈ positive k n := by
      rw [hT.rel₁, ← mem_labels hL _ hα, he]
    have e₂ : T.w₁ z ∈ T.P₂ ↔ a.act α ∈ positive k n := by
      rw [hT.rel₂, hT.step₁, ← mem_labels hM _ h₂, step ha (Coroot.act_injective a), he]
    have e₃ : T.w₂ (T.w₁ z) ∈ T.P₃ ↔ b.act (a.act α) ∈ positive k n := by
      rw [hT.rel₃, hT.step₁, hT.step₂, ← mem_labels hN _ h₃, step hb (Coroot.act_injective b),
        step ha (Coroot.act_injective a), he]
    by_cases h : restrict L α = 0
    · have hz₂ : restrict M (a.act α) = 0 := by rw [hP.step₁.comm, h, map_zero]
      refine Or.inl ⟨?_, e₁.trans ((same_sign hL ha hα h).trans e₂.symm),
        e₂.trans ((same_sign hM hb h₂ hz₂).trans e₃.symm)⟩
      change restrict L α ∉ P.support
      rw [h, Path.support, hP.first]
      simp [Finset.mem_neg', positiveWeights, CorootFibres.positive]
    · have hn₂ := nonzero_step hP.step₁ h
      have hn₃ := nonzero_step hP.step₂ hn₂
      refine Or.inr ⟨?_, e₁.trans ?_, e₂.trans ?_, e₃.trans ?_⟩
      · rw [Path.support, hP.first]
        rcases Finset.mem_union.mp hα with hp | hm
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem _ hp⟩)
        · refine Finset.mem_union_right _ (Finset.mem_neg'.mpr ?_)
          rw [← map_neg]
          exact Finset.mem_erase.mpr ⟨by rw [map_neg]; exact neg_ne_zero.mpr h,
            Finset.mem_image_of_mem _ (Finset.mem_neg'.mp hm)⟩
      · rw [hP.first]; exact (weight_sign hL hα h).symm
      · rw [hP.middle, ← hP.step₁.comm]; exact (weight_sign hM h₂ hn₂).symm
      · rw [hP.last, ← hP.step₁.comm, ← hP.step₂.comm]; exact (weight_sign hN h₃ hn₃).symm

end Langlands.Endoscopy.GenericIntertwining.ClassicalFold
