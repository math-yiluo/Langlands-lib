import Langlands.Endoscopy.Weighted.TransverseRootConstruction
import Langlands.Endoscopy.Weighted.FacetFaceDirection
import Langlands.Endoscopy.Weighted.RootLeviLine

/-! # The two refining charts of a root face -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard InvariantCut
open scoped ValuativeRel

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

variable {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] {ρ : Γ →* D.datum.Aut}
    {i : D.I}

namespace InvariantCut.Direction

/-- On the roots of the smallest invariant Levi containing `i`, the
restrictions of two directions vanishing on the base are proportional. -/
theorem cross_mul_rootLevi (h : InvariantCut ρ S) (a b : Direction ρ)
    (ha : S ⊆ a.zeros) (hb : S ⊆ b.zeros) {j : D.I} (hj : j ∈ (h.rootLevi i).roots) :
    a.z (D.datum.root i) * b.z (D.datum.root j) =
      b.z (D.datum.root i) * a.z (D.datum.root j) := by
  let z : Direction ρ := ⟨a.z (D.datum.root i) • b.z - b.z (D.datum.root i) • a.z,
    fun g x => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, a.fixed, b.fixed]⟩
  have hz : insert i S ⊆ z.zeros := by
    rintro k (rfl | hk)
    · change a.z (D.datum.root k) * b.z (D.datum.root k) -
        b.z (D.datum.root k) * a.z (D.datum.root k) = 0
      rw [mul_comm, sub_self]
    · have h₁ : a.z (D.datum.root k) = 0 := ha hk
      have h₂ : b.z (D.datum.root k) = 0 := hb hk
      change a.z (D.datum.root i) * b.z (D.datum.root k) -
        b.z (D.datum.root i) * a.z (D.datum.root k) = 0
      rw [h₁, h₂, mul_zero, mul_zero, sub_self]
  exact sub_eq_zero.mp (hj z.zeros z.cut hz)

end InvariantCut.Direction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Finite Γ] {π : UnramifiedQuotient F Γ} {C : LocalLevi π ρ S}

namespace LocalLevi

private theorem refine_chart (C : LocalLevi π ρ S) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (a : Fin (C.parabolics.n + 1)) :
    ∃ b : C.refinements ν, ∀ j ∈ (C.direction ν).zeros,
      0 ≤ (C.direction (C.chartVector b.val)).z (D.datum.root j) ↔
        0 ≤ (C.direction (C.chartVector a)).z (D.datum.root j) := by
  let m := C.direction ν
  let d := C.direction (C.chartVector a)
  let f : Direction ρ := ⟨Facet.refineDirection D m.z d.z, fun g x => by
    simp only [Facet.refineDirection, LinearMap.add_apply, LinearMap.smul_apply, m.fixed, d.fixed]⟩
  obtain ⟨τ, hτ⟩ := C.direction_bijective.surjective f
  have hz : (C.direction τ).zeros = S := by
    rw [hτ]
    ext j
    exact (Facet.refineDirection_signs m.z d.z j).1.trans
      (show j ∈ m.zeros ∧ j ∈ d.zeros ↔ j ∈ S by
        rw [show d.zeros = S from C.chart_zeros a]
        exact ⟨And.right, fun hj => ⟨hs hj, hj⟩⟩)
  obtain ⟨b, hb⟩ := C.exists_chart τ hz
  have hp : Dynamic.parabolic (C.torusMap τ) ≤ Dynamic.parabolic (C.torusMap ν) := by
    apply (C.parabolic_le_iff _ _).mpr
    intro j hj
    rw [hτ] at hj
    exact ((Facet.refineDirection_signs m.z d.z j).2.mp hj).elim
      (fun h => h.le) (fun h => h.1.ge)
  refine ⟨⟨b, hb.le.trans hp⟩, fun j hj => ?_⟩
  rw [C.chart_range] at hb
  have ht := Iff.intro ((C.parabolic_le_iff _ _).mp hb.le j)
    ((C.parabolic_le_iff _ _).mp hb.ge j)
  refine ht.trans ?_
  rw [hτ]
  have hm : m.z (D.datum.root j) = 0 := hj
  exact (Facet.refineDirection_signs m.z d.z j).2.trans (by simp [hm, d])

private theorem eq_of_sign {ν : cocharacterLattice C.P.torus}
    (hz : (C.direction ν).zeros = (C.invariantCut.rootLevi i).roots)
    (a b : C.refinements ν)
    (h : (0 < (C.direction (C.chartVector a.val)).z (D.datum.root i) ∧
        0 < (C.direction (C.chartVector b.val)).z (D.datum.root i)) ∨
      ((C.direction (C.chartVector a.val)).z (D.datum.root i) < 0 ∧
        (C.direction (C.chartVector b.val)).z (D.datum.root i) < 0)) : a = b := by
  have hle (a b : C.refinements ν)
      (h : (0 < (C.direction (C.chartVector a.val)).z (D.datum.root i) ∧
          0 < (C.direction (C.chartVector b.val)).z (D.datum.root i)) ∨
        ((C.direction (C.chartVector a.val)).z (D.datum.root i) < 0 ∧
          (C.direction (C.chartVector b.val)).z (D.datum.root i) < 0)) :
      SubgroupFunctor.range (C.parabolics.chart a.val).p ≤
        SubgroupFunctor.range (C.parabolics.chart b.val).p := by
    have ha := a.property
    have hb := b.property
    rw [C.chart_range] at ha hb
    rw [C.chart_range, C.chart_range, C.parabolic_le_iff]
    intro j hj
    by_cases hj' : j ∈ (C.direction ν).zeros
    · have he := Direction.cross_mul_rootLevi C.invariantCut _ _ (C.chart_zeros a.val).ge
        (C.chart_zeros b.val).ge (hz.le hj')
      by_contra! hn
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (mul_neg_of_pos_of_neg h₁ hn).not_ge (he.symm ▸ mul_nonneg h₂.le hj)
      · exact (mul_pos_of_neg_of_neg h₁ hn).not_ge (he.symm ▸ mul_nonpos_of_nonpos_of_nonneg h₂.le hj)
    · have hp := (C.parabolic_le_iff _ _).mp ha j hj
      by_contra! hn
      have hr := (C.parabolic_le_iff _ _).mp hb (D.datum.reflectionPerm j j)
      rw [show D.datum.root (D.datum.reflectionPerm j j) = -D.datum.root j from
        D.datum.root_eq_neg_iff.mpr rfl, map_neg, map_neg, neg_nonneg, neg_nonneg] at hr
      exact hj' (le_antisymm (hr hn.le) hp)
  exact Subtype.ext (C.parabolics.distinct (le_antisymm (hle a b h)
    (hle b a (h.imp And.symm And.symm))))

/-- A direction cutting out the root Levi and its ordered pair of
refining charts, distinguished by the sign of `i`. -/
structure RootFace (C : LocalLevi π ρ S) (i : D.I) where
  ν : cocharacterLattice C.P.torus
  zeros : (C.direction ν).zeros = (C.invariantCut.rootLevi i).roots
  pos : C.refinements ν
  neg : C.refinements ν
  positive : 0 < (C.direction (C.chartVector pos.val)).z (D.datum.root i)
  negative : (C.direction (C.chartVector neg.val)).z (D.datum.root i) < 0

theorem exists_rootFace (C : LocalLevi π ρ S) (hi : i ∉ S) : Nonempty (C.RootFace i) := by
  obtain ⟨ν, hν⟩ := C.exists_face_direction (C.invariantCut.rootLevi i)
  have hs := (C.invariantCut.rootLevi i).contains.trans hν.ge
  have hm := hν.ge (C.invariantCut.mem_rootLevi i)
  obtain ⟨a, b, ha, hb⟩ := C.exists_signed_charts hi
  obtain ⟨a', ha'⟩ := C.refine_chart ν hs a
  obtain ⟨b', hb'⟩ := C.refine_chart ν hs b
  refine ⟨⟨ν, hν, a', b', lt_of_le_of_ne ((ha' i hm).mpr ha.le) ?_,
    lt_of_not_ge (fun h => hb.not_ge ((hb' i hm).mp h))⟩⟩
  intro he
  exact hi ((C.chart_zeros a'.val).le he.symm)

theorem RootFace.dichotomy (P : C.RootFace i) (hi : i ∉ S) (a : C.refinements P.ν) :
    a = P.pos ∨ a = P.neg := by
  have hn : (C.direction (C.chartVector a.val)).z (D.datum.root i) ≠ 0 :=
    fun he => hi ((C.chart_zeros a.val).le he)
  rcases lt_or_gt_of_ne hn with h | h
  · exact Or.inr (eq_of_sign P.zeros a P.neg (.inr ⟨h, P.negative⟩))
  · exact Or.inl (eq_of_sign P.zeros a P.pos (.inl ⟨h, P.positive⟩))

end LocalLevi
end Langlands.Endoscopy.Weighted
