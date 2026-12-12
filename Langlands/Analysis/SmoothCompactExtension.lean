import Mathlib.Analysis.Distribution.Support
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Extending locally smooth compactly supported functions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

open Function Set
open scoped ContDiff Manifold

universe u v

variable {X : Type u} [TopologicalSpace X]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A compactly supported function with local smooth extensions around the image of its
support admits a single smooth compactly supported extension in the ambient space. -/
def SmoothCompactExtensionStatement
    {X : Type u} [TopologicalSpace X] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (e : X → V) (f : X → ℂ) : Prop :=
  Continuous e → HasCompactSupport f →
  (∀ x ∈ tsupport f, ∃ (U : Set V) (F : V → ℂ),
    IsOpen U ∧ e x ∈ U ∧ ContDiffOn ℝ ∞ F U ∧ (∀ y : X, e y ∈ U → f y = F (e y))) →
  ∃ F : V → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ x, F (e x) = f x

/-- Patch the local extensions by a smooth partition of unity on the compact image. -/
theorem smoothCompactExtension (e : X → V) (f : X → ℂ) :
    SmoothCompactExtensionStatement e f := by
  classical
  intro he hf hlocal
  let S := tsupport f
  let K := e '' S
  have hK : IsCompact K := hf.image he
  choose U F hU hUx hF hmatch using fun x : S => hlocal x x.property
  let B (x : S) : Set V := U x ∩ Metric.ball (e x) 1
  have hB (x : S) : IsOpen (B x) := (hU x).inter Metric.isOpen_ball
  have hBcover : K ⊆ ⋃ x : S, B x := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hUx ⟨x, hx⟩, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover B hB hBcover
  have hJ' : K ⊆ ⋃ j : J, B j.val := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hJ hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hix⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) hK.isClosed
    (fun j : J => B j.val) (fun j => hB j.val) hJ'
  let W (j : J) (y : V) := ρ j y • F j.val y
  have hW (j : J) : ContDiff ℝ ∞ (W j) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U j.val
    · exact (contMDiff_iff_contDiff.mp (ρ j).contMDiff).contDiffAt.smul
        ((hF j.val).contDiffAt ((hU j.val).mem_nhds hy))
    · have hnot : y ∉ tsupport (ρ j) := fun h => hy ((hρ j h).1)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (ρ j)).isOpen_compl.mem_nhds hnot] with z hz
      change ρ j z • F j.val z = 0
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  let H (y : V) := ∑ j : J, W j y
  let L : Set V := ⋃ j : J, Metric.closedBall (e j.val) 1
  have hL : IsCompact L := isCompact_iUnion fun _ : J => isCompact_closedBall _ _
  refine ⟨H, ContDiff.sum (fun j _ => hW j), HasCompactSupport.intro hL ?_, ?_⟩
  · intro y hy
    apply Finset.sum_eq_zero
    intro j _
    have hnot : y ∉ tsupport (ρ j) := by
      intro h
      exact hy (mem_iUnion.mpr ⟨j, Metric.ball_subset_closedBall (hρ j h).2⟩)
    change ρ j y • F j.val y = 0
    rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
  · intro x
    have hEq (j : J) : W j (e x) = ρ j (e x) • f x := by
      by_cases hx : e x ∈ U j.val
      · change ρ j (e x) • F j.val (e x) = ρ j (e x) • f x
        rw [hmatch j.val x hx]
      · change ρ j (e x) • F j.val (e x) = ρ j (e x) • f x
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hρ j h).1), zero_smul, zero_smul]
    simp only [H, hEq, ← Finset.sum_smul]
    by_cases hx : x ∈ S
    · have hsum : (∑ j : J, ρ j (e x)) = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_image_of_mem e hx)
      rw [hsum, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]

end Langlands.Analysis
