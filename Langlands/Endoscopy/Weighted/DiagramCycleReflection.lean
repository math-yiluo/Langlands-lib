import Langlands.Endoscopy.Weighted.DiagramCycleDescent

/-! # Reflection in an orthogonal orbit of simple roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle.Descent
open Nonstandard
open scoped Classical

variable {D : BasedDatum.{0,0,0}} {C : DiagramRootCycle D} {i : D.I} (R : C.Descent i)

/-- The simultaneous reflection formula on the character lattice. -/
def reflect (D : BasedDatum.{0,0,0}) (s : Finset D.I) (x : D.X) : D.X :=
  x - ∑ a ∈ s, D.datum.coroot' a x • D.datum.root a

theorem reflect_add (s : Finset D.I) (x y : D.X) :
    reflect D s (x + y) = reflect D s x + reflect D s y := by
  simp only [reflect,map_add,add_smul,Finset.sum_add_distrib]
  abel

variable {s : Finset D.I} {a : D.I}

theorem coroot_out (hs : s ⊆ C.orbit R.pivot) (ha : a ∈ C.orbit R.pivot) (hn : a ∉ s)
    (x : D.X) : D.datum.coroot' a (reflect D s x) = D.datum.coroot' a x := by
  rw [reflect,map_sub,map_sum,Finset.sum_eq_zero,sub_zero]
  intro b hb
  rw [map_smul,show D.datum.coroot' a (D.datum.root b) = 0 from
    R.orthogonal _ (hs hb) _ ha (by rintro rfl; contradiction),smul_zero]

theorem root_out (hs : s ⊆ C.orbit R.pivot) (ha : a ∈ C.orbit R.pivot) (hn : a ∉ s) :
    reflect D s (D.datum.root a) = D.datum.root a := by
  rw [reflect,Finset.sum_eq_zero,sub_zero]
  intro b hb
  rw [show D.datum.coroot' b (D.datum.root a) = 0 from
    R.orthogonal _ ha _ (hs hb) (by rintro rfl; contradiction),zero_smul]

theorem coroot_in (hs : s ⊆ C.orbit R.pivot) (ha : a ∈ s) (x : D.X) :
    D.datum.coroot' a (reflect D s x) = -D.datum.coroot' a x := by
  rw [reflect,map_sub,map_sum,Finset.sum_eq_single_of_mem a ha,map_smul,
    D.datum.coroot_root_two,smul_eq_mul]
  · ring
  · intro b hb hne
    rw [map_smul,show D.datum.coroot' a (D.datum.root b) = 0 from
      R.orthogonal _ (hs hb) _ (hs ha) hne,smul_zero]

theorem reflect_twice (hs : s ⊆ C.orbit R.pivot) (x : D.X) :
    reflect D s (reflect D s x) = x := by
  have he : ∑ a ∈ s, D.datum.coroot' a (reflect D s x) • D.datum.root a =
      -(∑ a ∈ s, D.datum.coroot' a x • D.datum.root a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a ha => by rw [R.coroot_in hs ha,neg_smul]
  rw [reflect,he,reflect]
  abel

theorem reflect_insert (hs : s ⊆ C.orbit R.pivot) (ha : a ∈ C.orbit R.pivot) (hn : a ∉ s)
    (x : D.X) : reflect D (insert a s) x = D.datum.reflection a (reflect D s x) := by
  rw [D.datum.reflection_apply,R.coroot_out hs ha hn,reflect,reflect,Finset.sum_insert hn]
  abel

theorem exists_root (hs : s ⊆ C.orbit R.pivot) (j : D.I) :
    ∃ b, D.datum.root b = reflect D s (D.datum.root j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨j,by simp [reflect]⟩
  | @insert a s hn ih =>
    obtain ⟨ha,hs⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨b,hb⟩ := ih hs
    exact ⟨D.datum.reflectionPerm a b,by rw [D.datum.root_reflectionPerm,hb,
      R.reflect_insert hs ha hn]⟩

theorem reflect_perm (j : D.I) :
    C.θ.weightEquiv (reflect D (C.orbit R.pivot) (D.datum.root j)) =
      reflect D (C.orbit R.pivot) (D.datum.root (C.perm j)) := by
  have he (k) : C.θ.weightEquiv (D.datum.root k) = D.datum.root (C.perm k) :=
    C.θ.toHom.root_weightMap_apply _ _ k
  rw [reflect,map_sub,map_sum,he,reflect]
  congr 1
  refine Finset.sum_equiv C.perm (fun a => by simp) fun a _ => ?_
  rw [map_smul,he,show D.datum.coroot' (C.perm a) (D.datum.root (C.perm j)) =
    D.datum.coroot' a (D.datum.root j) from C.θ.toHom.pairing]

theorem fixed {b : D.I} (hi : C.perm i = i)
    (hb : D.datum.root b = reflect D (C.orbit R.pivot) (D.datum.root i)) : C.perm b = b := by
  apply D.datum.root.injective
  rw [← show C.θ.weightEquiv (D.datum.root b) = D.datum.root (C.perm b) from
    C.θ.toHom.root_weightMap_apply _ _ b,hb,R.reflect_perm,hi]

theorem not_exchanged {b : D.I} (hi : ¬ C.Exchanged i)
    (hb : D.datum.root b = reflect D (C.orbit R.pivot) (D.datum.root i)) : ¬ C.Exchanged b := by
  rintro ⟨a,ha⟩
  obtain ⟨c,hc⟩ := R.exists_root (s := C.orbit R.pivot) (by exact Finset.Subset.refl _) a
  apply hi
  refine ⟨c,?_⟩
  have h := congrArg (reflect D (C.orbit R.pivot)) ha
  rw [hb,R.reflect_twice (Finset.Subset.refl _),reflect_add,← R.reflect_perm,← hc] at h
  exact h.trans (congrArg (_ + ·) (C.θ.toHom.root_weightMap_apply _ _ c))

theorem positive_height (hi : D.base.IsPos i) (hn : i ∉ D.base.support)
    (hs : s ⊆ C.orbit R.pivot) {j : D.I} (hj : D.datum.root j = reflect D s (D.datum.root i)) :
    D.base.IsPos j ∧ D.base.height j = D.base.height i - ∑ a ∈ s, D.datum.pairing i a := by
  induction s using Finset.induction_on generalizing j with
  | empty =>
    simp only [reflect,Finset.sum_empty,sub_zero] at hj
    obtain rfl := D.datum.root.injective hj
    simp [hi]
  | @insert a s ha ih =>
    obtain ⟨h₁,h₂⟩ := Finset.insert_subset_iff.mp hs
    have has := C.simple_of_cycle R.simple (C.mem_orbit.mp h₁)
    obtain ⟨b,hb⟩ := R.exists_root h₂ i
    obtain ⟨hp,he⟩ := ih h₂ hb
    have hba : b ≠ a := by
      rintro rfl
      have e := congrArg (reflect D s) hb
      rw [R.root_out h₂ h₁ ha,R.reflect_twice h₂] at e
      exact hn (D.datum.root.injective e ▸ has)
    rw [R.reflect_insert h₂ h₁ ha,← hb,← D.datum.root_reflectionPerm] at hj
    refine ⟨D.datum.root.injective hj ▸ hp.reflectionPerm has hba,?_⟩
    rw [D.datum.root_reflectionPerm,D.datum.reflection_apply,hb,R.coroot_out h₂ h₁ ha,
      ← hb,sub_eq_add_neg,← neg_smul] at hj
    rw [D.base.height_add_zsmul hj,D.base.height_one_of_mem_support has,he,Finset.sum_insert ha,
      smul_eq_mul,mul_one]
    change _ + -D.datum.pairing i a = _
    abel

theorem lower (hi : D.base.IsPos i) (hn : i ∉ D.base.support) {j : D.I}
    (hj : D.datum.root j = reflect D (C.orbit R.pivot) (D.datum.root i)) :
    D.base.IsPos j ∧ D.base.height j < D.base.height i := by
  obtain ⟨hp,he⟩ := R.positive_height hi hn (Finset.Subset.refl _) hj
  exact ⟨hp,he.trans_lt (sub_lt_self _ (Finset.sum_pos R.pos ⟨_,C.self_mem R.pivot⟩))⟩

end Langlands.Endoscopy.Weighted.DiagramRootCycle.Descent
