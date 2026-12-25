import Langlands.Stabilization.Ordinary.Local.TraceSpanFilter
import Langlands.Stabilization.Ordinary.Local.TraceStableRowsProof

/-! # Cutoffs and the support filter on spans of orbital evaluations -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

section Rows

variable {A : Tests.{0,0}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {C U : Set Y} {s : A.Index → A.Index →₀ ℂ} {R : Set A.Index}

private theorem support_mono (A : Tests.{0,0}) (p : A.Index → Y) :
    Monotone (fun U => (supportedOn A p U : Set (Dist A))) := by
  intro U V huv
  suffices supportedOn A p U ≤ supportedOn A p V from this
  exact iSup_le fun c => le_iSup (fun z : V => geometricAt A (classFilter p z.val))
    ⟨c.val, huv c.property⟩

private theorem eval_supported {i : A.Index} (hi : p i ∈ U) :
    A.eval i ∈ supportedOn A p U := by
  apply Submodule.mem_iSup_of_mem (p := fun c : U => geometricAt A (classFilter p c.val))
    ⟨p i, hi⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp
    (show {j | A.eval j f = 0} ∈ classFilter p (p i) from hf)
  have hv : p i ∈ V := mem_of_mem_nhds hV
  exact hsub (show i ∈ p ⁻¹' V from hv)

private theorem vanish_on_support {f : A.Q}
    (hf : ∀ c ∈ C, f ∈ vanishing A (classFilter p c)) :
    ∀ δ ∈ supportedOn A p C, δ f = 0 := by
  have h : supportedOn A p C ≤ LinearMap.ker (Module.Dual.eval ℂ A.Q f) := by
    refine iSup_le fun c δ hδ => ?_
    exact (Submodule.mem_dualAnnihilator δ).mp hδ _ (hf c.val c.property)
  exact fun _ hδ => h hδ

private theorem stable_row_mem {D : Submodule ℂ (Dist A)} {i : A.Index}
    (h : ∀ j ∈ (s i).support, A.eval j ∈ D) : stableRow A s i ∈ D := by
  change (∑ j ∈ (s i).support, s i j • A.eval j) ∈ D
  exact D.sum_mem fun j hj => D.smul_mem _ (h j hj)

private theorem stable_row_congr {i : A.Index} {f f' : A.Q}
    (h : ∀ j ∈ (s i).support, A.eval j f = A.eval j f') :
    stableRow A s i f = stableRow A s i f' := by
  rw [stableRow, Finsupp.linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j hj => congrArg (fun z : ℂ => s i j • z) (h j hj)

private theorem truncate_span {W : Set Y}
    (hrow : ∀ i, ∀ j ∈ (s i).support, p j ∈ W ↔ p i ∈ W)
    (htest : ∀ f : A.Q, ∃ b : A.Q, (∀ i, p i ∈ W → A.eval i b = A.eval i f) ∧
      ∀ i, p i ∉ W → A.eval i b = 0)
    {δ : Dist A} (hδ : δ ∈ stableSpan A s R) (hs : δ ∈ supportedOn A p (interior W)) :
    δ ∈ stableSpan A s (p ⁻¹' W ∩ R) := by
  choose b hb hz using htest
  let D := stableSpan A s (p ⁻¹' W ∩ R)
  have h : ∃ τ ∈ D, ∀ f : A.Q, τ f = δ (b f) := by
    clear hs
    change δ ∈ Submodule.span ℂ (stableRow A s '' R) at hδ
    induction hδ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      by_cases hw : p i ∈ W
      · refine ⟨stableRow A s i, Submodule.subset_span ⟨i, ⟨hw, hi⟩, rfl⟩, fun f => ?_⟩
        exact (stable_row_congr fun j hj => hb f j ((hrow i j hj).mpr hw)).symm
      · refine ⟨0, D.zero_mem, fun f => ?_⟩
        have he : stableRow A s i (b f) = stableRow A s i 0 :=
          stable_row_congr fun j hj => (hz f j (mt (hrow i j hj).mp hw)).trans (map_zero _).symm
        exact (he.trans (map_zero _)).symm
    | zero => exact ⟨0, D.zero_mem, fun _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, eu⟩ := hx
      obtain ⟨v, hv, ev⟩ := hy
      exact ⟨u + v, D.add_mem hu hv, fun f => congrArg₂ (· + ·) (eu f) (ev f)⟩
    | smul a x _ hx =>
      obtain ⟨u, hu, eu⟩ := hx
      exact ⟨a • u, D.smul_mem a hu, fun f => congrArg (a • ·) (eu f)⟩
  obtain ⟨τ, hτ, e⟩ := h
  have he : τ = δ := by
    apply LinearMap.ext
    intro f
    rw [e]
    have hv (c) (hc : c ∈ interior W) : b f - f ∈ vanishing A (classFilter p c) := by
      have hW : p ⁻¹' W ∈ classFilter p c := preimage_mem_comap (mem_interior_iff_mem_nhds.mp hc)
      change ∀ᶠ i in classFilter p c, A.eval i (b f - f) = 0
      filter_upwards [hW] with i hi
      rw [map_sub, hb f i hi, sub_self]
    have hzero := vanish_on_support hv δ hs
    rwa [map_sub, sub_eq_zero] at hzero
  exact he ▸ hτ

private theorem row_filter (hcut : StableCutoffs A s p C) (R : Set A.Index) :
    nearIn A p C (stableSpan A s R) =
      (𝓝ˢ C).lift' (fun U => (stableSpan A s (p ⁻¹' U ∩ R) : Set (Dist A))) := by
  have hm : Monotone (fun U => (stableSpan A s (p ⁻¹' U ∩ R) : Set (Dist A))) := by
    intro U V huv
    exact Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left R
      (Set.preimage_mono huv)))
  apply Filter.ext
  intro S
  rw [nearIn, mem_inf_principal, nearClasses, mem_lift'_sets (support_mono A p), mem_lift'_sets hm]
  constructor
  · rintro ⟨U, hU, hu⟩
    obtain ⟨W, hW, hw, hrow, _⟩ := hcut U hU
    have hsub : stableSpan A s (p ⁻¹' W ∩ R) ≤ supportedOn A p U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, ⟨hi, _⟩, rfl⟩
      exact stable_row_mem fun j hj => eval_supported (hw ((hrow i j hj).mpr hi))
    have hin : stableSpan A s (p ⁻¹' W ∩ R) ≤ stableSpan A s R :=
      Submodule.span_mono (Set.image_mono Set.inter_subset_right)
    exact ⟨W, hW, fun _ hδ => hu (hsub hδ) (hin hδ)⟩
  · rintro ⟨U, hU, hu⟩
    obtain ⟨W, hW, hw, hrow, htest⟩ := hcut U hU
    have hi : interior W ∈ 𝓝ˢ C := isOpen_interior.mem_nhdsSet.mpr
      (subset_interior_iff_mem_nhdsSet.mpr hW)
    exact ⟨interior W, hi, fun _ hs hδ => hu (hm hw (truncate_span hrow htest hδ hs))⟩

private theorem ordinary_filter (hcut : StableCutoffs A s p C) (R : Set A.Index) :
    nearIn A p C (regularSpan A R) =
      (𝓝ˢ C).lift' (fun U => (regularSpan A (p ⁻¹' U ∩ R) : Set (Dist A))) := by
  let d : A.Index → A.Index →₀ ℂ := fun i => Finsupp.single i 1
  have hc : StableCutoffs A d p C := by
    intro U hU
    obtain ⟨W, hW, hw, _, htest⟩ := hcut U hU
    refine ⟨W, hW, hw, ?_, htest⟩
    intro i j hj
    have hji : j = i := by simpa [d] using hj
    rw [hji]
  have he : stableRow A d = A.eval := by
    funext i
    simp [stableRow, d]
  simpa only [stableSpan, he, regularSpan] using row_filter hc R

end Rows

/-- Restricting the row index before spanning computes proximity on both spans. -/
theorem traceSpanFilter : TraceSpanFilterStatement.{s} := by
  intro F _ _ v H m hc D J n ρ hZ p A s C hC R
  have hcut := traceStableRows.2 F v H m hc D J n ρ hZ C hC
  exact ⟨ordinary_filter hcut R, row_filter hcut R⟩

end Langlands.Stabilization.Ordinary.Local
