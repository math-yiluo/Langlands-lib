import Langlands.Stabilization.Descent.DescentProjection

/-! # Passage to the quotient and openness of the induced homomorphism -/

namespace Langlands.Stabilization.Descent

universe u v

namespace DescentDiagram

variable {Q₁ Q₂ Q₃ : Type u} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
  [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
  (R : DescentDiagram Q₁ Q₂ Q₃)
  {Q : Type v} [CommGroup Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (a : Q₁ →ₜ* Q) (b : Q₂ →ₜ* Q) (c : Q₃ →ₜ* Q)

private theorem combine_apply (x : Q₁ × Q₂ × Q₃) :
    combine a b c x = a x.1 * b x.2.1 * c x.2.2 := rfl

private theorem annihilate_iff :
    R.Compatible a b c ↔ R.relations.range ≤ (combine a b c).toMonoidHom.ker := by
  constructor
  · rintro ⟨hi,hj,hk⟩ _ ⟨⟨i,j,k⟩,rfl⟩
    change combine a b c (R.relations (i,j,k)) = 1
    simp [combine_apply, relations, hi, hj, hk]
    rw [← mul_inv_rev, mul_inv_eq_one, mul_comm (b _), mul_assoc, mul_div_cancel]
  · intro h
    have hh (i : R.I) (j : R.J) (k : R.K) :
        combine a b c (R.relations (i,j,k)) = 1 := h ⟨_, rfl⟩
    refine ⟨fun i => ?_, fun j => ?_, fun k => ?_⟩
    · simpa [combine_apply, relations, mul_inv_eq_one] using hh i 1 1
    · simpa [combine_apply, relations, mul_inv_eq_one] using hh 1 j 1
    · simpa [combine_apply, relations, mul_inv_eq_one] using hh 1 1 k

private theorem factor_iff :
    R.Compatible a b c ↔ ∃! q : R.Infinity →ₜ* Q,
      ∀ x, q (R.project x) = combine a b c x := by
  rw [R.annihilate_iff]
  constructor
  · intro h
    let g := QuotientGroup.lift R.relations.range (combine a b c).toMonoidHom h
    have hg : Continuous g :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (combine a b c).continuous
    refine ⟨⟨g,hg⟩, fun _ => rfl, ?_⟩
    intro q hq
    apply ContinuousMonoidHom.ext
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective R.relations.range y
    exact hq x
  · rintro ⟨q,hq,_⟩ x hx
    have he : R.project x = 1 := (QuotientGroup.eq_one_iff _).mpr hx
    change combine a b c x = 1
    rw [← hq, he, map_one]

private theorem range_eq (q : R.Infinity →ₜ* Q)
    (hq : ∀ x, q (R.project x) = combine a b c x) :
    q.toMonoidHom.range = imageGroup a b c := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    have hs : Function.Surjective R.project := QuotientGroup.mk'_surjective _
    obtain ⟨x,rfl⟩ := hs t
    change q (R.project x) ∈ imageGroup a b c
    rw [hq]
    have ha : a.toMonoidHom.range ≤ imageGroup a b c := le_sup_left.trans le_sup_left
    have hb : b.toMonoidHom.range ≤ imageGroup a b c := le_sup_right.trans le_sup_left
    have hc : c.toMonoidHom.range ≤ imageGroup a b c := le_sup_right
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (ha ⟨x.1,rfl⟩) (hb ⟨x.2.1,rfl⟩)) (hc ⟨x.2.2,rfl⟩)
  · refine sup_le (sup_le ?_ ?_) ?_
    · rintro _ ⟨x,rfl⟩
      exact ⟨R.project (x,1,1), by simpa [combine_apply] using hq (x,1,1)⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨R.project (1,y,1), by simpa [combine_apply] using hq (1,y,1)⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨R.project (1,1,z), by simpa [combine_apply] using hq (1,1,z)⟩

private theorem ker_eq (q : R.Infinity →ₜ* Q)
    (hq : ∀ x, q (R.project x) = combine a b c x) :
    q.toMonoidHom.ker = (combine a b c).toMonoidHom.ker.map R.project := by
  apply le_antisymm
  · intro t ht
    have hs : Function.Surjective R.project := QuotientGroup.mk'_surjective _
    obtain ⟨x,rfl⟩ := hs t
    exact ⟨x, (hq x).symm.trans ht, rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (hq x).trans hx

private theorem open_of_range {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [T2Space Q] [BaireSpace Q]
    (q : G →ₜ* Q) (h : IsOpen (q.toMonoidHom.range : Set Q)) : IsOpenMap q := by
  let _ : BaireSpace q.toMonoidHom.range := h.baireSpace
  have ho := q.toMonoidHom.rangeRestrict.isOpenMap_of_sigmaCompact
    q.toMonoidHom.rangeRestrict_surjective (q.continuous.subtype_mk _)
  exact h.isOpenMap_subtype_val.comp ho

end DescentDiagram

open DescentDiagram

theorem descentProjection : DescentProjectionStatement.{u,v} := by
  intro Q₁ Q₂ Q₃ _ _ _ _ _ _ _ _ _ R Q _ _ _ a b c
  refine ⟨R.factor_iff a b c, fun q hq =>
    ⟨R.range_eq a b c q hq, R.ker_eq a b c q hq, ?_⟩⟩
  intro _ _ _ ho
  have hs : Function.Surjective R.project := QuotientGroup.mk'_surjective _
  have hc : Continuous R.project := (QuotientGroup.isQuotientMap_mk _).continuous
  have : SigmaCompactSpace R.Infinity := isSigmaCompact_univ_iff.mp
    ((Set.range_eq_univ.mpr hs) ▸ isSigmaCompact_range hc)
  apply open_of_range
  rw [R.range_eq a b c q hq]
  exact ho

end Langlands.Stabilization.Descent
