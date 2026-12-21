import Langlands.Endoscopy.Weighted.MassProduct
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Positive mass for products of adjacent chamber factors -/

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w

/-- Widen the interval and vary the parameter independently. Dominated convergence
on the finite chart region then gives a single interval for a tail of parameters. -/
theorem factorMass : FactorMassStatement.{t,u,w} := by
  intro B l _ Q _ ν D hD r hr hchart ε hε
  obtain ⟨Y, _, μ, L, h, hL, hfin, hm, hlim, hjoint⟩ := hchart
  let bad (p : ℝ × B) := {y | y ∈ L ∧ h p.2 y ∉ Set.Icc p.1⁻¹ p.1}
  have hbad (p) : MeasurableSet (bad p) :=
    hL.inter ((hm p.2) measurableSet_Icc).compl
  have hzero : Tendsto (fun p => μ (bad p)) (atTop ×ˢ l) (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    refine tendsto_measure_of_ae_tendsto_indicator _ MeasurableSet.empty hbad hL hfin
      (.of_forall fun _ _ hy => hy.1) ?_
    filter_upwards [(ae_restrict_iff' hL).mp hlim] with y hy
    by_cases hyL : y ∈ L
    · obtain ⟨c, hc, ht⟩ := hy hyL
      have ht' : Tendsto (fun p : ℝ × B => h p.2 y) (atTop ×ˢ l) (𝓝 c) :=
        ht.comp tendsto_snd
      have hi : Tendsto (fun p : ℝ × B => p.1⁻¹) (atTop ×ˢ l) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_fst
      filter_upwards [hi.eventually_lt ht' hc, ht'.eventually (gt_mem_nhds (lt_add_one c)),
        (eventually_ge_atTop (c + 1)).prod_inl l] with p hlow hupp hlarge
      exact iff_of_false (fun hp => hp.2 ⟨hlow.le, hupp.le.trans hlarge⟩) (Set.notMem_empty _)
    · exact .of_forall fun _ => iff_of_false (fun hp => hyL hp.1) (Set.notMem_empty _)
  obtain ⟨M, hM, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hzero.eventually (gt_mem_nhds hε)).curry).exists
  refine ⟨M⁻¹, M, inv_pos.mpr (zero_lt_one.trans_le hM), (inv_le_one_of_one_le₀ hM).trans hM, ?_⟩
  filter_upwards [hsmall, hjoint] with b hb hπ
  obtain ⟨π, ⟨hfst, hsnd⟩, heq⟩ := hπ
  have hmeas : MeasurableSet {x | x ∈ D b ∧ r b x ∉ Set.Icc M⁻¹ M} :=
    (hD b).inter ((hr b) measurableSet_Icc).compl
  rw [← hfst.measure_preimage hmeas.nullMeasurableSet]
  refine lt_of_le_of_lt ?_ hb
  refine le_trans (measure_mono_ae ?_) (hsnd.measure_preimage_le (bad (M, b)))
  filter_upwards [heq] with p hp
  rintro ⟨hx, hrx⟩
  obtain ⟨hy, hxy⟩ := hp hx
  exact ⟨hy, hxy ▸ hrx⟩

/-- Cover the reference event in the joint space. Only the event on the
left has to be measurable. -/
private theorem measure_le_of_joint_cover {Q Z : Type*} [MeasurableSpace Q] [MeasurableSpace Z]
    {ν : Measure Q} {μ : Measure Z} {π : Measure (Q × Z)} (hπ : Joint ν μ π)
    {E S : Set Z} {A : Set Q} (hE : MeasurableSet E)
    (h : ∀ᵐ p ∂π, p.2 ∈ E → p.1 ∈ A ∨ p.2 ∈ S) : μ E ≤ ν A + μ S := by
  calc
    μ E = π (Prod.snd ⁻¹' E) := (hπ.2.measure_preimage hE.nullMeasurableSet).symm
    _ ≤ π ((Prod.fst ⁻¹' A) ∪ (Prod.snd ⁻¹' S)) := measure_mono_ae h
    _ ≤ π (Prod.fst ⁻¹' A) + π (Prod.snd ⁻¹' S) := measure_union_le _ _
    _ ≤ ν A + μ S := add_le_add (hπ.1.measure_preimage_le A) (hπ.2.measure_preimage_le S)

/-- A finite union of the orbital exceptions costs at most half the reference mass. -/
theorem productMass : ProductMassStatement.{t,u,v,w} := by
  intro B l _ Q _ ν D hD J _ r hr hchart Z _ μ K W hprod
  obtain ⟨E, hEK, hE, hpos, hfin, hjoint⟩ := hprod
  let δ := μ E / 2
  let ε := δ / (Fintype.card J + 1 : ℝ≥0∞)
  have hδ : 0 < δ := ENNReal.div_pos hpos.ne' (by norm_num)
  have hδfin : δ ≠ ∞ := ENNReal.div_ne_top hfin (by norm_num)
  have hε : 0 < ε := ENNReal.div_pos hδ.ne' (by finiteness)
  choose c M hc hcm hsmall using fun j =>
    factorMass B l Q ν D hD (r j) (hr j) (hchart j) ε hε
  refine ⟨δ, ∏ j, c j, ∏ j, M j, hδ, Finset.prod_pos (fun j _ => hc j),
    Finset.prod_le_prod₀ (fun j _ => (hc j).le) (fun j _ => hcm j), ?_⟩
  filter_upwards [eventually_all.mpr hsmall, hjoint] with b hb hπ
  obtain ⟨π, hπ, heq⟩ := hπ
  let bad (j : J) := {x | x ∈ D b ∧ r j b x ∉ Set.Icc (c j) (M j)}
  have hbad : ν b (⋃ j, bad j) ≤ δ := by
    calc
      ν b (⋃ j, bad j) ≤ ∑ j, ν b (bad j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : J, ε := Finset.sum_le_sum (fun j _ => (hb j).le)
      _ = (Fintype.card J : ℝ≥0∞) * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card J + 1 : ℝ≥0∞) * ε := mul_le_mul_left le_self_add ε
      _ = δ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  apply (ENNReal.add_le_add_iff_left hδfin).mp
  rw [show δ + δ = μ E from ENNReal.add_halves _]
  refine le_trans (measure_le_of_joint_cover hπ hE ?_) (add_le_add_left hbad _)
  filter_upwards [heq] with p hp
  intro hz
  obtain ⟨hx, hw⟩ := hp hz
  by_cases hmem : p.1 ∈ ⋃ j, bad j
  · exact Or.inl hmem
  have hgood (j : J) : r j b p.1 ∈ Set.Icc (c j) (M j) := by
    by_contra h
    exact hmem (Set.mem_iUnion.mpr ⟨j, hx, h⟩)
  refine Or.inr ⟨hEK hz, ?_⟩
  rw [hw]
  exact ⟨Finset.prod_le_prod₀ (fun j _ => (hc j).le) (fun j _ => (hgood j).1),
    Finset.prod_le_prod₀ (fun j _ => (hc j).le.trans (hgood j).1) (fun j _ => (hgood j).2)⟩

theorem massProduct : MassProductStatement.{t,u,v,w} := ⟨factorMass, productMass⟩

end Langlands.Endoscopy.Weighted.Unramified
