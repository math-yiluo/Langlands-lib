import Langlands.Endoscopy.Weighted.FacetAlcovePanel
import Langlands.Endoscopy.Weighted.FacetAlcoveLattice
import Langlands.Endoscopy.Weighted.FacetOppositeGrade
import Langlands.Endoscopy.Weighted.FacetAlcoveIndex
import Langlands.Endoscopy.Weighted.FacetAlcoveStrictStatement

/-! # Adjacent alcove fixers are incomparable -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open scoped CategoryTheory.MonObj _root_.Topology RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v w c y : ToralPoint D ℚ}

private theorem increasing_grade (hw : t.Position w) (hv : t.Position v) (hy : t.Position y)
    {a : R} (ha : t.Occurs w 0 a) (he : w (D.datum.root a) = v (D.datum.root a))
    (hlt : v (D.datum.root a) < y (D.datum.root a)) :
    ∃ z ∈ t.grade v 0, z.1 = 0 ∧ z.2 a ≠ 0 ∧
      ∀ b : R, ¬ v (D.datum.root b) < y (D.datum.root b) → z.2 b = 0 := by
  classical
  obtain ⟨z, ⟨-, hden, -, heq⟩, hza⟩ := ha
  let keep (b : R) := w (D.datum.root b) = v (D.datum.root b) ∧
    v (D.datum.root b) < y (D.datum.root b)
  have hkeep (τ : TameOperator k) (b : R) : keep (t.index τ b) ↔ keep b := by
    dsimp only [keep]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;>
      linarith [hw τ b, hv τ b, hy τ b]
  refine ⟨(0, fun b => if keep b then z.2 b else 0), ?_, rfl, ?_, ?_⟩
  · refine ⟨fun _ => rfl, fun b hb => ?_, fun τ χ => ?_, fun τ b => ?_⟩
    · by_cases h : keep b
      · rw [show rootDepth v 0 b = rootDepth w 0 b by simp [rootDepth, h.1]] at hb
        exact (ite_eq_left h).trans (hden b hb)
      · exact ite_eq_right h
    · simp
    · by_cases h : keep b
      · have hd : rootDepth v 0 b = rootDepth w 0 b := by simp [rootDepth, h.1]
        simpa only [ite_eq_left h, ite_eq_left ((hkeep τ b).mpr h), hd] using heq τ b
      · simp [hkeep τ b, h]
  · simpa only [ite_eq_left (show keep a from ⟨he, hlt⟩)] using hza
  · intro b hb
    exact ite_eq_right (fun h : keep b => hb h.2)

private theorem small_strict_bound (v y : ToralPoint D ℚ) (a : R) (q : WithTop ℚ)
    (hv : (rootDepth v 0 a : WithTop ℚ) ≤ q)
    (hs : ¬ v (D.datum.root a) < y (D.datum.root a) → (rootDepth v 0 a : WithTop ℚ) < q) :
    ∀ᶠ s in 𝓝 (0 : ℚ), 0 < s →
      (rootDepth ((1 - s) • v + s • y) 0 a : WithTop ℚ) < q := by
  by_cases h : v (D.datum.root a) < y (D.datum.root a)
  · refine Eventually.of_forall fun s hpos => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ?_) hv
    apply sub_lt_sub_left
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith [mul_pos hpos (sub_pos.mpr h)]
  · by_cases ht : q = ⊤
    · simp [ht]
    obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.mp ht
    have hd := WithTop.coe_lt_coe.mp (hs h)
    have hcont : ContinuousAt (fun s : ℚ => rootDepth ((1 - s) • v + s • y) 0 a) 0 := by
      simp only [rootDepth, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      fun_prop
    have hd' : rootDepth ((1 - (0 : ℚ)) • v + (0 : ℚ) • y) 0 a < d := by simpa using hd
    filter_upwards [hcont.tendsto.eventually (eventually_lt_nhds hd')] with s hlt
    exact fun _ => WithTop.coe_lt_coe.mpr hlt

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words I} {N : ℕ}

namespace Chart.Realizes

private theorem lattice_not_le_of_occurs (hC : C.Realizes t) (f : C.Coordinates)
    (hw : t.Position w) (hv : t.Position v) (hy : t.Regular y) (hvy : t.InClosure v y)
    {a : R} (ha : t.Occurs w 0 a) (he : w (D.datum.root a) = v (D.datum.root a))
    (hc : c (D.datum.root a) < v (D.datum.root a)) (hlt : v (D.datum.root a) < y (D.datum.root a)) :
    ¬ f.lattice y 0 ≤ f.lattice c 0 := by
  obtain ⟨z, hz, hzt, hza, hzs⟩ := increasing_grade hw hv hy.1 ha he hlt
  obtain ⟨X, rfl⟩ := (hC.leading_range 0 hv f).ge hz
  have hnear : ∀ᶠ s in 𝓝 (0 : ℚ), ∀ b : R, 0 < s →
      (rootDepth ((1 - s) • v + s • y) 0 b : WithTop ℚ) <
        P.graded.val ((f.coords X.val).2 b) := by
    apply eventually_all.mpr
    intro b
    refine small_strict_bound v y b _ (((f.mem_lattice v 0 X.val).mp X.property).2 b) ?_
    exact fun h => (P.graded.ker_reduce _ ⟨(f.coords X.val).2 b, X.property.2 b⟩).mp (hzs b h)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hu zero_lt_one)
  obtain ⟨hu', h1⟩ := lt_min_iff.mp hs'
  obtain ⟨hp, hyp⟩ := hvy.towards hv hy hs h1.le
  have hX : X.val ∈ f.strict ((1 - s) • v + s • y) 0 := by
    refine (f.mem_strict _ _ X.val).mpr ⟨fun χ => ?_, fun b => hsub ⟨hl.trans hs, hu'⟩ b hs⟩
    exact (P.graded.ker_reduce 0 (f.toralPiece v 0 X χ)).mp
      (LinearMap.congr_fun hzt χ)
  have hXy := f.strict_le y 0 (f.strict_zero_le_of_sameAlcove hC hp hy.1 hyp.symm hX)
  intro hle
  have hXc := ((f.mem_lattice c 0 X.val).mp (hle hXy)).2 a
  apply hza
  exact (P.graded.ker_reduce _ ⟨(f.coords X.val).2 a, X.property.2 a⟩).mpr
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (sub_lt_sub_left hc 0)) hXc)

/-- The depth-zero lattice on the `y` side of a single separating wall
has a vector outside the depth-zero lattice on the `c` side. -/
theorem lattice_not_le_of_adjacent (hC : C.Realizes t)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (f : C.Coordinates) (hy : t.Regular y) (hc : t.Regular c)
    (hsep : ∃ H, {J | t.IsWall J ∧ Separates J c y} = {H}) :
    ¬ f.lattice y 0 ≤ f.lattice c 0 := by
  obtain ⟨H, hsep⟩ := hsep
  have hH : H ∈ {J | t.IsWall J ∧ Separates J c y} := by
    rw [hsep]
    exact Set.mem_singleton H
  obtain ⟨hwall, hcross⟩ := hH
  obtain ⟨v, hv, hvH⟩ := hcross.2.2
  have hvy : t.InClosure v y := by
    apply Transport.inClosure_of_only_wall hwall hvH hy
    rintro J hJ ⟨p, hp, hpJ⟩
    have h : J ∈ {J | t.IsWall J ∧ Separates J c y} :=
      ⟨hJ, hc.2 J hJ, hy.2 J hJ, p, (convex_segment (𝕜 := ℚ) c y).segment_subset hv
        (right_mem_segment ℚ c y) hp, hpJ⟩
    rwa [hsep, Set.mem_singleton_iff] at h
  obtain ⟨a, q, rfl, ⟨w, hw, ha⟩, -⟩ := hwall
  have he : w (D.datum.root a) = v (D.datum.root a) := hw.2.trans hvH.2.symm
  rcases (Transport.separates_rootLevel_iff hc.1 hy.1 a q).mp hcross with h | h
  · exact hC.lattice_not_le_of_occurs f hw.1 hvH.1 hy hvy ha he
      (by rw [hvH.2]; exact h.1) (by rw [hvH.2]; exact h.2)
  · obtain ⟨b, hb, hocc⟩ := ha.exists_opposite hN hD hW hC hw.1
    refine hC.lattice_not_le_of_occurs f hw.1 hvH.1 hy hvy hocc ?_ ?_ ?_
    · rw [hb, map_neg, map_neg, he]
    · rw [hb, map_neg, map_neg, neg_lt_neg_iff, hvH.2]
      exact h.2
    · rw [hb, map_neg, map_neg, neg_lt_neg_iff, hvH.2]
      exact h.1

/-- For a single separating wall the fixer of the alcove of `y` is
not contained in that of `c`. -/
theorem alcoveFixer_not_le_of_adjacent (hC : C.Realizes t)
    (hN : WaldspurgerGood N (ringChar k)) (hD : Module.finrank ℤ D.X ≤ N)
    (hW : C.NormalizedBy W) (f : C.Coordinates) (hy : t.Regular y) (hc : t.Regular c)
    (hsep : ∃ H, {J | t.IsWall J ∧ Separates J c y} = {H}) :
    ¬ C.alcoveFixer t y ≤ C.alcoveFixer t c := by
  intro h
  have hi := Subgroup.relIndex_eq_one.mpr h
  rw [hC.alcoveFixer_relIndex hN hD hW f hy hc] at hi
  exact hC.lattice_not_le_of_adjacent hN hD hW f hy hc hsep (AddSubgroup.relIndex_eq_one.mp hi)

end Chart.Realizes

/-- Across a single separating wall the fixer at `y` is not contained in the fixer at `c`. -/
theorem alcoveFixerSeparation : AlcoveFixerSeparationStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P C t W N c y hC hN hD hW f hy hc hsep
  exact hC.alcoveFixer_not_le_of_adjacent hN hD hW f hy hc hsep

end Langlands.Endoscopy.Weighted.Facet
