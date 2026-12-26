import Langlands.Stabilization.Ordinary.Local.TraceGermSpans
import Langlands.Stabilization.Ordinary.Local.TraceGermImageProof
import Langlands.Stabilization.Ordinary.Local.TraceSpanFilterProof

/-! # Detecting singular conditions on the ambient regular locus -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Filter

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

section Rows

variable {A : Tests.{0,0}} {Y : Type s} [TopologicalSpace Y] {p : A.Index → Y}
  {C : Set Y} {R : Set A.Index} {g : Dist A →ₗ[ℂ] Dist A} {L : Submodule ℂ (Dist A)}
  {r : A.Index → Dist A}

private theorem rows_detect (r : A.Index → Dist A) (R : Set A.Index)
    (h : Filter.map g ((𝓝ˢ C).lift' (fun U =>
      (Submodule.span ℂ (r '' (p ⁻¹' U ∩ R)) : Set (Dist A)))) = 𝓟 (L : Set (Dist A)))
    (N : Submodule ℂ (Dist A)) :
    L ≤ N ↔ ∀ᶠ i in regularNear A p C, i ∈ R → g (r i) ∈ N := by
  have hm : Monotone (fun U =>
      (Submodule.span ℂ (r '' (p ⁻¹' U ∩ R)) : Set (Dist A))) := by
    intro U V huv
    exact Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left R
      (Set.preimage_mono huv)))
  change (N : Set (Dist A)) ∈ 𝓟 (L : Set (Dist A)) ↔ _
  rw [← h, mem_map, mem_lift'_sets hm]
  constructor
  · rintro ⟨U, hU, hu⟩
    exact mem_comap.mpr ⟨U, hU, fun i hi hr => hu (Submodule.subset_span ⟨i, ⟨hi, hr⟩, rfl⟩)⟩
  · intro ht
    obtain ⟨U, hU, hu⟩ := mem_comap.mp ht
    refine ⟨U, hU, ?_⟩
    change Submodule.span ℂ (r '' (p ⁻¹' U ∩ R)) ≤ N.comap g
    apply Submodule.span_le.mpr
    rintro _ ⟨i, ⟨hi, hr⟩, rfl⟩
    exact hu hi hr

private theorem span_lower
    (hd : ∀ N : Submodule ℂ (Dist A),
      L ≤ N ↔ ∀ᶠ i in regularNear A p C, i ∈ R → g (r i) ∈ N) (U) (hU : U ∈ 𝓝ˢ C) :
    L ≤ Submodule.span ℂ ((g ∘ r) '' (p ⁻¹' U ∩ R)) := by
  apply (hd _).mpr
  exact mem_comap.mpr ⟨U, hU, fun i hi hr => Submodule.subset_span ⟨i, ⟨hi, hr⟩, rfl⟩⟩

private theorem stable_span_le (A : Tests.{0,0}) (s : A.Index → A.Index →₀ ℂ) (R) :
    stableSpan A s R ≤ stableDual A s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, _, rfl⟩
  exact (Submodule.mem_dualAnnihilator _).mpr fun _ hf => (Submodule.mem_iInf _).mp hf i

end Rows

/-- The two regular row families detect all linear conditions on the corresponding
singular spaces and span them in sufficiently small neighborhoods. -/
theorem traceGermSpans : TraceGermSpansStatement.{s} := by
  intro F _ _ v H G j hj m hc hm D J n ρ hZ p R A s C hC hfd L S g hg
  obtain ⟨he, ht⟩ := traceGermImage F v H G j hj m hc hm D J n ρ hZ C hC
  obtain ⟨ho, hs⟩ := ht g hg
  have h1 := ho (regularSpan A R) (Set.Subset.refl _)
  have h2 := hs (stableSpan A s R) (Set.Subset.refl _) (stable_span_le A s R)
  obtain ⟨hf, hf'⟩ := traceSpanFilter F v H m hc D J n ρ hZ C hC R
  rw [hf] at h1
  rw [hf'] at h2
  have d1 := rows_detect A.eval R h1
  have d2 := rows_detect (stableRow A s) R h2
  refine ⟨?_, ?_, fun N => ⟨d1 N, d2 N⟩⟩
  · intro U hU
    refine le_antisymm (Submodule.span_le.mpr ?_) (span_lower d1 U hU)
    rintro _ ⟨i, _, rfl⟩
    exact he.le (hg.1 ⟨A.eval i, rfl⟩)
  · obtain ⟨W, hW, hw⟩ := mem_comap.mp ((d2 S).mp le_rfl)
    refine ⟨W, hW, fun U hU hu => le_antisymm (Submodule.span_le.mpr ?_) (span_lower d2 U hU)⟩
    rintro _ ⟨i, ⟨hi, hr⟩, rfl⟩
    exact hw (show i ∈ p ⁻¹' W from hu hi) hr

end Langlands.Stabilization.Ordinary.Local
