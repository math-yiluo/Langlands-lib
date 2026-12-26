import Langlands.Stabilization.Local.WeightedReal.RealCorrectionGerm
import Langlands.Stabilization.Local.WeightedReal.ProjectedCorrectionProof
import Langlands.Stabilization.Local.Weighted.Expansions.RootExpansionProof

/-! # Logarithmic expansions from rank-one pole calculations -/

noncomputable section

open CategoryTheory AlgebraicGeometry Classical
open Langlands.GroupScheme Langlands.GMFamily Langlands.Endoscopy
open Langlands.Stabilization.Local.Weighted SimultaneousTransfer
open scoped CategoryTheory.MonObj RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

section Lines

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma on_multiple {x y : V} (n : ℕ) (h : y ∈ ℝ ∙ (n • x)) : y ∈ ℝ ∙ x :=
  Submodule.mem_span_singleton_trans h
    ((ℝ ∙ x).nsmul_mem (Submodule.mem_span_singleton_self x) n)

omit [FiniteDimensional ℝ V] in
private lemma split_on_line {S : Finset V} {f : V → V} (hf : ∀ β ∈ S, f β ∈ ℝ ∙ β)
    (β : V) : splitRho S f β ∈ ℝ ∙ β := by
  unfold splitRho
  generalize S.card = k
  induction k generalizing β with
  | zero => exact (ℝ ∙ β).zero_mem
  | succ k ih =>
    rw [splitRhoAux]
    split_ifs with h
    · apply (ℝ ∙ β).sub_mem (hf β h)
      apply Submodule.sum_mem
      intro δ hδ
      obtain ⟨n, _, rfl⟩ := (Finset.mem_filter.mp hδ).2
      exact on_multiple n (ih _)
    · exact (ℝ ∙ β).zero_mem

private lemma project_on_line (L : Submodule ℝ V) {S : Finset V} {f : V → V}
    (hf : ∀ β ∈ S, f β ∈ ℝ ∙ β) (α : L) : projectedRho L S f α ∈ ℝ ∙ α := by
  apply Submodule.sum_mem
  intro β hb
  obtain ⟨hβ, rfl⟩ := Finset.mem_filter.mp hb
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hf β hβ)
  apply Submodule.mem_span_singleton.mpr
  exact ⟨t, by rw [← ht]; exact (map_smul L.orthogonalProjectionOnto t β).symm⟩

end Lines

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ} {p : rationalPoints M}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a L : Submodule ℝ E} (C : RealCorrection D p R L)

private lemma pull_on_line {S : Finset C.B} {f : C.B → C.B} (hf : ∀ β ∈ S, f β ∈ ℝ ∙ β)
    (α : L) : C.descendVector S f α ∈ ℝ ∙ α := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (project_on_line C.b hf (C.coord α))
  exact Submodule.mem_span_singleton.mpr ⟨t, by
    rw [RealCorrection.descendVector, ← ht, map_smul, LinearIsometryEquiv.symm_apply_apply]⟩

private lemma real_lines (h : ∀ β : C.roots, ∃ t : ℝ, (C.tests β).coroot = t • β.val) :
    (∀ α, C.modified α ∈ ℝ ∙ α) ∧ (∀ α, C.original α ∈ ℝ ∙ α) := by
  have hl (β) (hβ : β ∈ C.roots) : C.leading β ∈ ℝ ∙ β := by
    obtain ⟨t, ht⟩ := h ⟨β, hβ⟩
    rw [RealCorrection.leading, rankOneLeading, dite_eq_left hβ]
    apply Submodule.smul_mem
    exact Submodule.mem_span_singleton.mpr ⟨t, ht.symm⟩
  constructor
  · apply pull_on_line C
    intro β _
    exact project_on_line C.B (S := C.roots) (f := splitRho C.roots C.leading)
      (fun r _ => split_on_line hl r) β
  · apply pull_on_line C
    intro β _
    apply Submodule.sum_mem
    intro δ hd
    obtain ⟨n, _, rfl⟩ := (Finset.mem_filter.mp hd).2
    exact on_multiple n (project_on_line C.B (S := indivisibleRoots C.roots) (f := C.leading)
      (fun r hr => hl r (Finset.mem_filter.mp hr).1) _)

omit [FiniteDimensional ℝ E] in
private lemma scalar_eq {ρ : L → L} (h : ∀ α, ρ α ∈ ℝ ∙ α) (α : L) :
    ρ α = poleScalar L ρ α • α := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (h α)
  unfold poleScalar
  rw [← ht]
  by_cases hα : α = 0
  · simp [hα]
  · rw [inner_smul_right, mul_div_cancel_right₀ _ (inner_self_ne_zero.mpr hα)]

private lemma pole_expansion (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hL : L ∈ leviSpaces R a) {ρ : L → L} (h : ∀ α, ρ α ∈ ℝ ∙ α) :
    RealPoleExpansion R a L ρ (fun H => correctionFamily L ρ (expRootBase H)) := by
  let t : L → {s : ℝ // s ≠ 0} := fun _ => ⟨1, one_ne_zero⟩
  obtain ⟨_, hdiag, hs⟩ := projectedCorrection_spec R a hR ha L hL (poleScalar L ρ) t
  have he (K : Submodule ℝ E) :
      realLeviValue R a L K (fun H => correctionFamily L ρ (expRootBase H)) =
        projectedCorrection R a L K (poleScalar L ρ) t := by
    funext H
    have hb : realRootBase R a L t H = expRootBase (L.orthogonalProjectionOnto H.val.val) := by
      funext α
      simp only [realRootBase, t, one_mul, expRootBase, pullRoot,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rfl
    rw [realLeviValue, projectedCorrection, hb, ← funext (scalar_eq h)]
  refine ⟨scalar_eq h, ?_, ?_⟩
  · exact (he L).trans (((hs L hL le_rfl).2 Expansions.rootExpansion).trans hdiag)
  · intro K hK hk
    obtain ⟨hm, hc⟩ := hs K hK hk
    have e := (he K).trans (hc Expansions.rootExpansion)
    exact ⟨e, e.symm ▸ hm⟩

theorem realCorrectionGerm (R : Finset E) (a L : Submodule ℝ E) (C : RealCorrection D p R L) :
    RealCorrectionGermStatement R a L C := by
  intro hR ha hL h
  obtain ⟨hm, ho⟩ := real_lines C h
  refine ⟨?_, pole_expansion hR ha hL hm, pole_expansion hR ha hL ho,
    pole_expansion hR ha hL (fun α => (ℝ ∙ α).sub_mem (hm α) (ho α))⟩
  intro H α hα
  have hmem := ((projectedCorrection_spec R a hR ha L hL (poleScalar L C.modified)
    (fun _ => ⟨1, one_ne_zero⟩)).1 α hα).1
  exact H.property _ hmem

end Langlands.Stabilization.Local.WeightedReal.LogGerms
