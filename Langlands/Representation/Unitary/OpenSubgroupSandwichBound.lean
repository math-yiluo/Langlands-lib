import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Mathlib.GroupTheory.Index

/-! # Smoothed operator bounds from an open subgroup of index two -/

noncomputable section

open Function MeasureTheory MeasureTheory.Measure Set
open scoped CompactlySupported
open Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Analysis

variable {G E : Type*} [Group G] [TopologicalSpace G] [topGroup : IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : G →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)
  (μ : Measure G) [μ.IsHaarMeasure] (H : Subgroup G)

private def pullbackCompactTest (f : C_c(G, ℂ)) {e : H → G}
    (he : Topology.IsClosedEmbedding e) : C_c(H, ℂ) :=
  ⟨⟨fun x => f (e x), f.continuous.comp he.continuous⟩,
    f.hasCompactSupport.comp_isClosedEmbedding he⟩

local notation "op" => integratedCompactSupportAction π hπ μ
local notation "ν" => μ.comap H.subtype
local notation "opH" => integratedCompactSupportAction (π.comp H.subtype)
  (hπ.comp (continuous_subtype_val.prodMap continuous_id)) ν

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
private theorem restrict_eq_map_comap (hH : IsOpen (H : Set G)) :
    (ν).map H.subtype = μ.restrict H := by
  have h := hH.isOpenEmbedding_subtypeVal.measurableEmbedding.map_comap μ
  rwa [Subtype.range_coe] at h

omit [IsTopologicalGroup G] in
private theorem integratedCompactSupportAction_apply_eq_coset_sum (hH : IsOpen (H : Set G))
    (t : G ≃ₜ G) (ht : MeasurePreserving t μ μ)
    (hpre : t ⁻¹' (H : Set G)ᶜ = H) (f : C_c(G, ℂ)) (v : E) :
    op f v = (∫ x : H, f x.val • π x.val v ∂ν) +
      ∫ x : H, f (t x.val) • π (t x.val) v ∂ν := by
  let e : H → G := H.subtype
  have he : MeasurableEmbedding e := hH.isOpenEmbedding_subtypeVal.measurableEmbedding
  have ht' : MeasurableEmbedding (t ∘ e) := t.measurableEmbedding.comp he
  have hcomp : (ν).map (t ∘ e) = μ.restrict (H : Set G)ᶜ := by
    rw [← Measure.map_map ht.measurable he.measurable, restrict_eq_map_comap μ H hH]
    calc
      (μ.restrict H).map t = (μ.restrict (t ⁻¹' (H : Set G)ᶜ)).map t := by rw [hpre]
      _ = μ.restrict (H : Set G)ᶜ := by
        rw [← Measure.restrict_map ht.measurable hH.measurableSet.compl, ht.map_eq]
  have hsplit : (ν).map e + (ν).map (t ∘ e) = μ := by
    rw [restrict_eq_map_comap μ H hH, hcomp, Measure.restrict_add_restrict_compl hH.measurableSet]
  have hint := integrable_compactSupport_action π hπ μ f v
  rw [← hsplit] at hint
  calc
    op f v = ∫ x, f x • π x v ∂((ν).map e + (ν).map (t ∘ e)) := by
      rw [hsplit, integratedCompactSupportAction_apply]
    _ = _ := by
      rw [integral_add_measure hint.left_of_add_measure hint.right_of_add_measure,
        he.integral_map, ht'.integral_map]
      rfl

/-- A bound for fixed compact smoothings on an open subgroup of index at most two
gives the same bound on the ambient group for families lying in the subgroup. -/
def OpenSubgroupSandwichBoundStatement [μ.IsMulRightInvariant] : Prop :=
  have := topGroup;
  ∀ (hH : IsOpen (H : Set G)),
    letI : IsFiniteMeasureOnCompacts (ν) := IsFiniteMeasureOnCompacts.comap' μ
      continuous_subtype_val hH.isOpenEmbedding_subtypeVal.measurableEmbedding
    (H = ⊤ ∨ H.index = 2) →
    (∀ a x, ‖π a x‖ = ‖x‖) →
    ∀ (ι : Type*) (a : ι → H) (w : ι → ℝ),
      (∀ f g : C_c(H, ℂ), ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
        ‖opH f * π (a i).val * opH g‖ ≤ B * w i) →
      ∀ f g : C_c(G, ℂ), ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
        ‖op f * π (a i).val * op g‖ ≤ B * w i

variable [μ.IsMulRightInvariant]

set_option maxHeartbeats 600000 in
include topGroup in
theorem openSubgroupSandwichBound : OpenSubgroupSandwichBoundStatement π hπ μ H := by
  intro hH
  let : IsFiniteMeasureOnCompacts (ν) := IsFiniteMeasureOnCompacts.comap' μ
    continuous_subtype_val hH.isOpenEmbedding_subtypeVal.measurableEmbedding
  intro hindex hunit ι a w hsand f g
  have he := (H.isClosed_of_isOpen hH).isClosedEmbedding_subtypeVal
  let f₀ := pullbackCompactTest (H := H) f he
  let g₀ := pullbackCompactTest (H := H) g he
  rcases hindex with htop | htwo
  · have hmeasure : (ν).map H.subtype = μ := by
      rw [restrict_eq_map_comap μ H hH, htop, Subgroup.coe_top, Measure.restrict_univ]
    have hop (k : C_c(G, ℂ)) : op k = opH (pullbackCompactTest H k he) := by
      ext v
      change (∫ x, k x • π x v ∂μ) = ∫ x : H, k x.val • π x.val v ∂ν
      have hme : MeasurableEmbedding (H.subtype : H → G) :=
        hH.isOpenEmbedding_subtypeVal.measurableEmbedding
      calc
        _ = ∫ x, k x • π x v ∂((ν).map H.subtype) := by rw [hmeasure]
        _ = _ := hme.integral_map (fun x => k x • π x v)
    simpa only [hop f, hop g] using hsand f₀ g₀
  obtain ⟨p, hp⟩ := Subgroup.index_eq_two_iff'.mp htwo
  obtain ⟨q, hq⟩ := Subgroup.index_eq_two_iff.mp htwo
  let tl := Homeomorph.mulLeft p
  let tr := Homeomorph.mulRight q
  have hpl : tl ⁻¹' (H : Set G)ᶜ = H := by
    ext x
    change (¬ p * x ∈ H) ↔ x ∈ H
    rw [xor_iff_iff_not.mp (hp x), not_not]
  have hqr : tr ⁻¹' (H : Set G)ᶜ = H := by
    ext x
    change (¬ x * q ∈ H) ↔ x ∈ H
    rw [xor_iff_iff_not.mp (hq x), not_not]
  let f₁ := pullbackCompactTest (H := H) f (tl.isClosedEmbedding.comp he)
  let g₁ := pullbackCompactTest (H := H) g (tr.isClosedEmbedding.comp he)
  have hf : op f = opH f₀ + π p * opH f₁ := by
    ext v
    rw [integratedCompactSupportAction_apply_eq_coset_sum π hπ μ H hH tl
      (measurePreserving_mul_left μ p) hpl]
    change _ = (∫ x : H, f x.val • π x.val v ∂ν) +
      π p (∫ x : H, f (p * x.val) • π x.val v ∂ν)
    have hint : Integrable (fun x : H => f (p * x.val) • π x.val v) (ν) :=
      integrable_compactSupport_action (π.comp H.subtype)
        (hπ.comp (continuous_subtype_val.prodMap continuous_id)) ν f₁ v
    rw [← ContinuousLinearMap.integral_comp_comm (π p) hint]
    have htl (x : G) : tl x = p * x := rfl
    simp only [htl, map_mul, mul_apply_eq_comp, map_smul]
  have hg : op g = opH g₀ + opH g₁ * π q := by
    ext v
    rw [integratedCompactSupportAction_apply_eq_coset_sum π hπ μ H hH tr
      (measurePreserving_mul_right μ q) hqr]
    change _ = (∫ x : H, g x.val • π x.val v ∂ν) +
      ∫ x : H, g (x.val * q) • π x.val (π q v) ∂ν
    have htr (x : G) : tr x = x * q := rfl
    simp only [htr, map_mul, mul_apply_eq_comp]
  have hL (S : E →L[ℂ] E) : ‖π p * S‖ ≤ ‖S‖ := by
    have hp' : ‖π p‖ ≤ 1 := (π p).opNorm_le_bound zero_le_one fun v => by rw [hunit, one_mul]
    calc
      ‖π p * S‖ ≤ ‖π p‖ * ‖S‖ := norm_mul_le _ _
      _ ≤ ‖S‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp' (norm_nonneg S)
  have hR (S : E →L[ℂ] E) : ‖S * π q‖ ≤ ‖S‖ := by
    have hq' : ‖π q‖ ≤ 1 := (π q).opNorm_le_bound zero_le_one fun v => by rw [hunit, one_mul]
    calc
      ‖S * π q‖ ≤ ‖S‖ * ‖π q‖ := norm_mul_le _ _
      _ ≤ ‖S‖ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq' (norm_nonneg S)
  obtain ⟨B₀₀, hB₀₀, h₀₀⟩ := hsand f₀ g₀
  obtain ⟨B₀₁, hB₀₁, h₀₁⟩ := hsand f₀ g₁
  obtain ⟨B₁₀, hB₁₀, h₁₀⟩ := hsand f₁ g₀
  obtain ⟨B₁₁, hB₁₁, h₁₁⟩ := hsand f₁ g₁
  refine ⟨(B₀₀ + B₀₁) + (B₁₀ + B₁₁), add_nonneg (add_nonneg hB₀₀ hB₀₁)
    (add_nonneg hB₁₀ hB₁₁), fun i => ?_⟩
  let S (F L : C_c(H, ℂ)) := opH F * π (a i).val * opH L
  have heq : op f * π (a i).val * op g =
      (S f₀ g₀ + S f₀ g₁ * π q) + (π p * S f₁ g₀ + π p * (S f₁ g₁ * π q)) := by
    rw [hf, hg]
    simp only [S, add_mul, mul_add, mul_assoc]
    abel
  rw [heq, add_mul, add_mul, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_add_le _ _).trans (add_le_add (h₀₀ i) ((hR _).trans (h₀₁ i)))
  · exact (norm_add_le _ _).trans (add_le_add ((hL _).trans (h₁₀ i))
      ((hL _).trans ((hR _).trans (h₁₁ i))))

end Langlands.Analysis
