import Langlands.Stabilization.Ordinary.Local.TraceDiagonalCoordinates
import Langlands.Stabilization.Ordinary.Local.RowGermCoordinatesProof
import Langlands.Stabilization.Ordinary.Local.TraceGermSpansProof

/-! # Diagonal recovery for the actual invariant and stable rows -/

open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s w z

namespace Langlands.Stabilization.Ordinary.Local

private theorem row_evaluation {A : Tests.{0,0}} {Y : Type s} [TopologicalSpace Y]
    {p : A.Index → Y} {C : Set Y} {g : Dist A →ₗ[ℂ] Dist A}
    (hg : ShalikaRepresentative A p C g) (R : Set A.Index) (r : A.Index → Dist A)
    (h : nearIn A p C (Submodule.span ℂ (r '' R)) =
      (𝓝ˢ C).lift' fun U => (Submodule.span ℂ (r '' (p ⁻¹' U ∩ R)) : Set (Dist A)))
    (f : A.Q) : ∀ᶠ i in regularNear A p C ⊓ 𝓟 R, g (r i) f = r i f := by
  have hm : Monotone (fun U =>
      (Submodule.span ℂ (r '' (p ⁻¹' U ∩ R)) : Set (Dist A))) := by
    intro U V huv
    exact Submodule.span_mono (Set.image_mono (Set.inter_subset_inter_left R
      (Set.preimage_mono huv)))
  have he : ∀ᶠ x in nearIn A p C (Submodule.span ℂ (r '' R)), g x f = x f :=
    (hg.2 f).filter_mono inf_le_left
  rw [h, Filter.Eventually, mem_lift'_sets hm] at he
  obtain ⟨U, hU, hu⟩ := he
  exact eventually_inf_principal.mpr (mem_comap.mpr ⟨U, hU, fun i hi hr =>
    hu (Submodule.subset_span ⟨i, ⟨hi, hr⟩, rfl⟩)⟩)

private theorem stable_combination {A : Tests.{0,0}} {L : Submodule ℂ (Dist A)}
    {g : Dist A →ₗ[ℂ] Dist A} (hg : LinearMap.range g ≤ L)
    (s : A.Index → A.Index →₀ ℂ) {Γ : Type w} (a : Module.Basis Γ ℂ L) (i : A.Index) (k : Γ) :
    ∑ t ∈ (s i).support, s i t * rowGermCoord a (g (A.eval t)) k =
      rowGermCoord a (g (stableRow A s i)) k := by
  have hm (x) : g x ∈ L := hg ⟨x, rfl⟩
  let e := (a.coord k).comp (g.codRestrict L hm)
  have he (x) : rowGermCoord a (g x) k = e x := by
    simp only [rowGermCoord, dite_eq_left (hm x)]
    rfl
  simp only [he]
  rw [stableRow, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem traceDiagonalCoordinates : TraceDiagonalCoordinatesStatement.{s,w,z} := by
  intro F _ _ v H G j hj m hc hm D J n ρ hz p R A s C hC hfd P L B g hg
  obtain ⟨ho, hs⟩ := traceSpanFilter F v H m hc D J n ρ hz C hC R
  have heq : L = supportedOn A p C :=
    (traceGermImage F v H G j hj m hc hm D J n ρ hz C hC).1
  have hdet := (traceGermSpans F v H G j hj m hc hm D J n ρ hz C hC g hg).2.2
  rw [← heq] at hdet
  have do' (N : Submodule ℂ (Dist A)) : L ≤ N ↔ ∀ᶠ i in P, g (A.eval i) ∈ N :=
    (hdet N).1.trans eventually_inf_principal.symm
  have ds (N : Submodule ℂ (Dist A)) : B ≤ N ↔ ∀ᶠ i in P, g (stableRow A s i) ∈ N :=
    (hdet N).2.trans eventually_inf_principal.symm
  have ordinary := rowGermCoordinates.{0,0,w,0} A P L A.eval g
    (row_evaluation hg R A.eval ho) do'
  have stable := rowGermCoordinates.{0,0,z,w} A P B (stableRow A s) g
    (row_evaluation hg R (stableRow A s) hs) ds
  refine ⟨ordinary.1, stable.1, ?_⟩
  intro Γ a Δ _ b
  filter_upwards [stable.2 L inf_le_left Δ b Γ a] with i hi k
  exact (stable_combination hg.1 s a i k).trans (hi k)

end Langlands.Stabilization.Ordinary.Local
