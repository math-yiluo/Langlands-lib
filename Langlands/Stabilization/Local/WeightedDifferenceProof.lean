import Langlands.Stabilization.Local.WeightedDifference

/-! # Subtraction at the endpoints and compactness of the theta difference -/

noncomputable section
open Classical Finset

namespace Langlands.Stabilization.Local.LinkPair

universe u v w r s t
variable {L : Type r} [PartialOrder L] [OrderBot L] [OrderTop L] [Fintype L]
    {M : L → LeviChart.{u,v,w}} {Γ : Type s} (D : LinkPair M Γ)

theorem defectFormula : D.DefectFormula := by
  intro γ f
  have top : (∑ l, D.IE l γ (D.θE l f)) - ∑ l, D.I l γ (D.θE l f) = D.defect γ f := by
    rw [← sum_sub_distrib, sum_eq_single_of_mem ⊤ (mem_univ _)]
    · rw [D.diagE]
      rfl
    · intro l _ hl
      rw [D.proper l hl, sub_self]
  have bot : (∑ l, D.I l γ (D.θ l f)) - ∑ l, D.I l γ (D.θE l f) =
      D.I ⊥ γ (D.difference f) := by
    rw [← sum_sub_distrib, sum_eq_single_of_mem ⊥ (mem_univ _)]
    · rw [difference, LinearMap.sub_apply, map_sub]
    · intro l _ hl
      rw [D.above l hl, sub_self]
  rw [D.linkE, D.link, ← top, ← bot, sub_add_sub_cancel]

theorem stabilized_zero (h : D.Stabilized) (γ : Γ) (f : (M ⊤).orb.compact.Q) :
    D.defect γ f = 0 := by
  rw [defect, LinearMap.comp_apply, LinearMap.sub_apply, h γ f, sub_self]

theorem compactIdentity (h : D.Stabilized) : D.CompactIdentity := by
  intro γ f
  have e := D.defectFormula γ f
  rw [D.stabilized_zero h γ f, ← neg_sub (D.cI γ f), neg_add_eq_sub] at e
  exact (sub_eq_zero.mp e.symm).symm

variable {H : Type t} [Group H] [MulAction H (M ⊥).G] {supp : Γ → Set (M ⊥).G}

theorem atInfinity (h : D.Support H supp) : D.AtInfinity H supp := by
  intro f
  obtain ⟨K,hK,v⟩ := h.ordinary f
  obtain ⟨N,hN,w⟩ := h.endoscopic f
  refine ⟨K ∪ N, hK.union hN, fun γ hd => ?_⟩
  have sub (A : Set (M ⊥).G) (ha : A ⊆ K ∪ N) : Disjoint (supp γ) (saturation H A) := by
    apply hd.mono_right
    rintro x ⟨m,y,hy,rfl⟩
    exact ⟨m,y,ha hy,rfl⟩
  dsimp only at v w
  rw [D.defectFormula, w γ (sub N Set.subset_union_right), v γ (sub K Set.subset_union_left),
    sub_zero, zero_add]

private theorem heights (B : LeviChart) {K : Set B.G} (hK : IsCompact K) :
    (B.height.height '' K).Finite := by
  have loc : IsLocallyConstant B.height.height := B.height.loc.comp (B.height.origin + ·)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rw [← Set.range_domRestrict]
  apply IsLocallyConstant.range_finite
  rw [IsLocallyConstant.iff_eventually_eq]
  intro k
  exact (continuous_subtype_val.continuousAt (x := k)).eventually (loc.eventually_eq k)

theorem compactDifference (compact : OrbitalChart.CompactClassStatement.{u,v,w})
    (h : D.Support H supp) (hs : D.Stabilized) : D.CompactDifference := by
  intro f
  obtain ⟨K,hK,hf⟩ := D.atInfinity h f
  have fin := heights (M ⊥) hK
  refine ((compact (M ⊥).orb).2 _).mpr ⟨fin.toFinset, fun i hi => ?_⟩
  refine h.detects _ _ (fun γ hγ => ?_) i rfl
  rw [← hf γ, D.stabilized_zero hs]
  apply Set.disjoint_left.mpr
  rintro x hx ⟨m,y,hy,rfl⟩
  apply hi
  apply fin.mem_toFinset.mpr
  exact ⟨y, hy, (h.invariant m y).symm.trans (hγ _ hx)⟩

theorem weightedDifference : WeightedDifferenceStatement.{u,v,w,r,s,t} := by
  intro compact L _ _ _ _ M Γ D
  exact ⟨D.defectFormula, D.compactIdentity, fun _ _ _ _ h =>
    ⟨D.atInfinity h, D.compactDifference compact h⟩⟩

end Langlands.Stabilization.Local.LinkPair
