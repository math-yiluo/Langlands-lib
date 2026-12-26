import Langlands.Stabilization.Global.CuspidalSections

/-! # Separation by sums over finite twist orbits -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Global

universe i r k z y

private theorem separateSums {T : Type} (U : Subalgebra ℂ (T → ℂ))
    (h : ∀ a b : T, a ≠ b → ∃ f ∈ U, f a ≠ f b)
    (C D : Finset T) (hc : C.Nonempty) (hd : Disjoint C D) :
    ∃ f ∈ U, (∑ p ∈ C, f p) ≠ ∑ p ∈ D, f p := by
  classical
  obtain ⟨a, ha⟩ := hc
  let S := (C ∪ D).erase a
  have step : ∀ b : S, ∃ f ∈ U, f a ≠ 0 ∧ f b.val = 0 := by
    intro b
    obtain ⟨g, hg, hne⟩ := h a b.val (Finset.ne_of_mem_erase b.property).symm
    exact ⟨g - algebraMap ℂ (T → ℂ) (g b.val), U.sub_mem hg (U.algebraMap_mem _),
      sub_ne_zero.mpr hne, sub_self (g b.val)⟩
  choose f hf hne hz using step
  let g := ∏ b : S, f b
  have gmem : g ∈ U := U.prod_mem fun b _ => hf b
  have ga : g a ≠ 0 := by
    simp only [g, Finset.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => hne b
  have gb : ∀ b ∈ S, g b = 0 := by
    intro b hb
    simp only [g, Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,hb⟩ : S)) (hz ⟨b,hb⟩)
  have left : ∑ p ∈ C, g p = g a := by
    apply Finset.sum_eq_single_of_mem a ha
    intro b hb hba
    exact gb b (Finset.mem_erase.mpr ⟨hba, Finset.mem_union_left D hb⟩)
  have right : ∑ p ∈ D, g p = 0 := by
    apply Finset.sum_eq_zero
    intro b hb
    have hba : b ≠ a := fun e => Finset.disjoint_left.mp hd ha (e ▸ hb)
    exact gb b (Finset.mem_erase.mpr ⟨hba, Finset.mem_union_right C hb⟩)
  exact ⟨g, gmem, by rwa [left, right]⟩

theorem cuspidalSections : CuspidalSectionsStatement.{i,r,k,z,y} := by
  classical
  refine ⟨separateSums, ?_⟩
  intro A P R h o
  obtain ⟨D⟩ := h o
  have common : ∀ φ ∈ D.functions, ∃ X : A.Fam, D.Q.bound.Contains X ∧
      (∀ a, (R.basis o.1 a).value (X.val o.1) = φ ⟨o.1, a⟩) ∧
      ∀ j, R.trace j X = φ (R.orbit j) := by
    intro φ hφ
    obtain ⟨q, hq, hc, hr, ht⟩ := D.extend φ hφ
    obtain ⟨f, hf⟩ := D.Q.image _ hc
    choose g hg hb using fun m => D.Q.representatives m (q m) (hq m)
    have hm : ∀ m, (A.row m).transfer f = (A.row m).stable (g m) := by
      intro m
      exact (hf m).trans ((congrArg (D.Q.stable m) (hg m).symm).trans
        (D.Q.stable_eq m (g m)))
    refine ⟨⟨g, f, hm⟩, hb, ?_, ?_⟩
    · intro a
      exact (D.Q.reference_eq o.1 a (g o.1)).symm.trans
        ((congrArg (D.Q.reference o.1 a) (hg o.1)).trans (hr a))
    · intro j
      exact (D.Q.occurrence_eq j (g (R.ambient j))).symm.trans
        ((congrArg (D.Q.occurrence j) (hg (R.ambient j))).trans (ht j))
  refine ⟨⟨D.Q.bound, D.functions, D.support, common⟩, D.seed, D.mem, D.nonzero, ?_⟩
  intro t ht hne hseed
  obtain ⟨f, hf, hs⟩ := separateSums D.algebra D.separates (D.fibre o) (D.fibre t)
    D.present (D.disjoint t ht hne hseed)
  exact ⟨fun s => ∑ p ∈ D.fibre s, f p, hs.symm, D.multiply f hf⟩

end Langlands.Stabilization.Global
