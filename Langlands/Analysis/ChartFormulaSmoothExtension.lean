import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smooth extension along coordinates in which the charts are smooth

Let `ι : M → V` be a topological embedding of a manifold into a finite-dimensional real
normed space. Suppose that near every point the preferred chart is the restriction of a map
that is smooth on an open subset of `V`. Then every smooth compactly supported function on `M`
is the restriction along `ι` of a smooth function on `V`.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Analysis

/-- **Smooth extension along chart-smooth coordinates.** Let `M` be a smooth manifold modelled
on the real normed space `E`, and let `ι : M → V` be inducing, where `V` is finite-dimensional.
Assume that for every `y` the chart at `y` agrees on its source with `Ψ ∘ ι`, where `Ψ` is
smooth on an open set `W ⊆ V` containing the image of that source. Then every smooth compactly
supported `f : M → ℂ` is of the form `Φ ∘ ι` with `Φ : V → ℂ` smooth. -/
theorem exists_contDiff_extension_of_chartFormula
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (ι : M → V) (hι : IsInducing ι)
    (hchart : ∀ y : M, ∃ (W : Set V) (Ψ : V → E), IsOpen W ∧ ContDiffOn ℝ ∞ Ψ W ∧
      ∀ w ∈ (chartAt E y).source, ι w ∈ W ∧ chartAt E y w = Ψ (ι w))
    (f : M → ℂ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ f) (hfc : HasCompactSupport f) :
    ∃ Φ : V → ℂ, ContDiff ℝ ∞ Φ ∧ ∀ w, f w = Φ (ι w) := by
  classical
  -- local extensions
  have hloc : ∀ y : M, ∃ (U : Set V) (Fy : V → ℂ), IsOpen U ∧ ι y ∈ U ∧
      ContDiffOn ℝ ∞ Fy U ∧ ∀ w, ι w ∈ U → Fy (ι w) = f w := by
    intro y
    obtain ⟨W, Ψ, hW, hΨ, hfor⟩ := hchart y
    set φ := chartAt E y with hφ
    obtain ⟨O, hO, hOeq⟩ := hι.isOpen_iff.mp φ.open_source
    have hfφ : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := by
      have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (f ∘ φ.symm) φ.target :=
        hf.comp_contMDiffOn (contMDiffOn_chart_symm (x := y))
      exact contMDiffOn_iff_contDiffOn.mp h1
    let U : Set V := O ∩ (W ∩ Ψ ⁻¹' φ.target)
    have hUo : IsOpen U :=
      hO.inter (hΨ.continuousOn.isOpen_inter_preimage hW φ.open_target)
    refine ⟨U, (f ∘ φ.symm) ∘ Ψ, hUo, ?_, ?_, ?_⟩
    · have hy : y ∈ φ.source := mem_chart_source E y
      obtain ⟨hyW, hyΨ⟩ := hfor y hy
      refine ⟨?_, hyW, ?_⟩
      · change y ∈ ι ⁻¹' O
        rw [hOeq]
        exact hy
      · change Ψ (ι y) ∈ φ.target
        rw [← hyΨ]
        exact φ.map_source hy
    · refine hfφ.comp (hΨ.mono fun u hu => hu.2.1) fun u hu => hu.2.2
    · intro w hw
      have hws : w ∈ φ.source := by
        rw [← hOeq]
        exact hw.1
      obtain ⟨_, hwΨ⟩ := hfor w hws
      simp only [Function.comp_apply, ← hwΨ, φ.left_inv hws]
  choose U Fy hUo hyU hFy hFyeq using hloc
  -- a smooth partition of unity on `V` subordinate to the local extension domains
  have hsc : IsCompact (ι '' tsupport f) := hfc.isCompact.image hι.continuous
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, V) hsc.isClosed U hUo
    (by
      rintro _ ⟨w, -, rfl⟩
      exact mem_iUnion.mpr ⟨w, hyU w⟩)
  refine ⟨fun u => ∑ᶠ y, ρ y u • Fy y u, ?_, ?_⟩
  · have h : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ fun u => ∑ᶠ y, ρ y u • Fy y u := by
      apply ρ.contMDiff_finsum_smul
      intro y u hu
      have hu' : u ∈ U y := hρ y hu
      exact ((hFy y).contDiffAt ((hUo y).mem_nhds hu')).contMDiffAt
    exact contMDiff_iff_contDiff.mp h
  · intro w
    have hterm : ∀ y, ρ y (ι w) • Fy y (ι w) = ρ y (ι w) • f w := by
      intro y
      by_cases h0 : ρ y (ι w) = 0
      · simp [h0]
      · have hmem : ι w ∈ U y := hρ y (subset_tsupport _ (Function.mem_support.mpr h0))
        rw [hFyeq y w hmem]
    simp only [hterm]
    rw [← finsum_smul]
    by_cases hw : w ∈ tsupport f
    · rw [ρ.sum_eq_one ⟨w, hw, rfl⟩, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hw, smul_zero]

end Langlands.Analysis
