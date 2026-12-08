import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonStrictIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonStrictIntegral

/-! # Adjacent singleton presentations on the convergence half-plane -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open MeasureTheory Set

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] [MeasurableSpace F]
  {n : ℕ} {i j : Fin n} {π : Blocks F (singletons n)}

/-- The presentation agrees with the defining integral throughout the open
half-plane of the effective exponent difference. -/
def IsAdjacentPresentationOnHalfPlane (μ : AdditiveHaarMeasure F) (e : Fin n → ℂ)
    (P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
      (permutedParameter (adjacentPerm i j))) : Prop :=
  ∀ s : Fin n → ℂ, 0 < (s i - s j + e i - e j).re →
    P.IsRegularAt s ∧ IsIntertwiningIntegral μ (adjacentPerm i j) π s (P.value s)

theorem IsAdjacentPresentationOnHalfPlane.isUnnormalizedPresentation
    {μ : AdditiveHaarMeasure F} {e : Fin n → ℂ} (hij : j.val = i.val + 1)
    {P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
      (permutedParameter (adjacentPerm i j))}
    (hP : IsAdjacentPresentationOnHalfPlane μ e P) :
    IsUnnormalizedPresentation μ (adjacentPerm i j) π P := by
  refine ⟨(e j - e i).re, fun s hs => hP s ?_⟩
  have hgap := hs _ (mem_permutationInversions_adjacentPerm hij)
  simp only [Complex.sub_re, Complex.add_re] at hgap ⊢
  linarith

private theorem exists_adjacentPresentation_on_halfPlane [BorelSpace F]
    (hij : j.val = i.val + 1) (μ : AdditiveHaarMeasure F)
    (χ : ∀ a : Fin (singletons n).length, Langlands.GeneralLinear ((singletons n).size a) F →* ℂˣ)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (χ a x : ℂ)) ∈ (π a).space)
    (e : Fin n → ℂ) (r : ℂ → ℂ) (hr : Differentiable ℂ r)
    (hrne : ∀ z, 0 < z.re → r z ≠ 0)
    (hA : ∀ s : Fin n → ℂ, 0 < (s i - s j + e i - e j).re →
      ∃ A, IsIntertwiningIntegral μ (adjacentPerm i j) π s A)
    (hcoeff : ∀ (f : ∀ s : Fin n → ℂ, inducedKFinite π s),
      (∀ s (k : unitaryCompact F n), (f s).val k.val = (f 0).val k.val) →
      ∀ k : Matrix.unitaryGroup (Fin n) F,
        ∃ G : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧
          ∀ s : Fin n → ℂ, 0 < (s i - s j + e i - e j).re →
            G s = r (s i - s j + e i - e j) *
              ∫ x, adjacentSwapIntegrand F i j (f s).val (Unitary.toUnits k) x
                ∂(Measure.pi fun _ => μ.measure)) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsAdjacentPresentationOnHalfPlane μ e P ∧
        ∃ d : ℂ → ℂ, Differentiable ℂ d ∧ d ≠ 0 ∧
          ∀ s, P.den s = d (s i - s j) := by
  classical
  let u (s : Fin n → ℂ) := s i - s j + e i - e j
  have hu : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu.continuous)
  have hji : j ≠ i := by omega
  let s₀ : Fin n → ℂ := fun k => if k = i then 1 - e i + e j else 0
  have hs₀ : s₀ ∈ C := by
    change 0 < (s₀ i - s₀ j + e i - e j).re
    simp only [s₀, hji, ↓reduceIte]
    ring_nf
    simp
  let A (s : Fin n → ℂ) : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) :=
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec (s : Fin n → ℂ) (hs : s ∈ C) :
      IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den : (Fin n → ℂ) → ℂ := r ∘ u
  have hden_ne (s : Fin n → ℂ) (hs : s ∈ C) : den s ≠ 0 := hrne (u s) hs
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := χ) (χ' := fun k => χ ((adjacentPerm i j)⁻¹ k))
    (h := borelFlatWeight) (h' := borelFlatWeight) (hχ := hχ) (hχmem := hχmem)
    (hχ' := fun k => hχ ((adjacentPerm i j)⁻¹ k)) (hχ'mem := fun k => hχmem _)
    (θ' := permutedParameter (adjacentPerm i j)) (fun k => differentiable_apply _) hC
    ⟨s₀, hs₀⟩ A (hr.comp hu) hden_ne (fun f k => by
      let flat (s : Fin n → ℂ) := borelFlatWeight.shift χ hχ hχmem 0 s f
      have hflat (s : Fin n → ℂ) (k' : unitaryCompact F n) :
          (flat s).val k'.val = (flat 0).val k'.val := by
        rw [show flat 0 = f from FlatWeight.shift_self χ borelFlatWeight hχ hχmem 0 f]
        exact congrFun (FlatWeight.kRestriction_shift χ borelFlatWeight hχ hχmem 0 s f) k'
      obtain ⟨G, hGd, hGs⟩ := hcoeff flat hflat (compactToUnitary k)
      refine ⟨G, hGd, fun s hs => ?_⟩
      rw [hGs s hs]
      congr 1
      rw [kRestriction_apply, toUnits_compactToUnitary]
      exact ((hAspec s hs) (flat s) k.val).2)
  refine ⟨P, ?_, fun z => r (z + e i - e j), hr.comp
    ((differentiable_id.add_const _).sub_const _), ?_, fun s => congrFun hPden s⟩
  · intro s hs
    refine ⟨?_, ?_⟩
    · change P.den s ≠ 0
      rw [hPden]
      exact hden_ne s hs
    · rw [hPval s hs]
      exact hAspec s hs
  · intro h
    exact hden_ne s₀ hs₀ (congrFun h (s₀ i - s₀ j))

/-- A real singleton swap presentation realizes the nonzero integral on the strict half-plane
and has a denominator that is entire in the coordinate difference. -/
theorem exists_real_adjacentSingleton_strictPresentation_with_denominator
    (hij : j.val = i.val + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsAdjacentPresentationOnHalfPlane μ (fun k => (d k).exponent) P ∧
      (∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re → P.value s ≠ 0) ∧
      ∃ r : ℂ → ℂ, Differentiable ℂ r ∧ r ≠ 0 ∧ ∀ s, P.den s = r (s i - s j) := by
  obtain ⟨P, hP, hden⟩ := exists_adjacentPresentation_on_halfPlane hij μ (realSingletonChar d) hχ
    hχmem (fun k => (d k).exponent) RealRankOneMoments.chartRegularizer
    RealRankOneMoments.differentiable_chartRegularizer (fun _ => real_chartRegularizer_ne_zero)
    (fun s hs => by
      obtain ⟨A, hA, _⟩ :=
        exists_real_adjacentSingleton_intertwiningIntegral_ne_zero hij d hχ hχmem μ s hs
      exact ⟨A, hA⟩)
    (fun f hflat k => by
      obtain ⟨G, hGd, hGs⟩ := exists_differentiable_real_adjacentSwapIntegral d hχ hij μ f hflat k
      exact ⟨G, hGd, fun s hs => (hGs s hs).2⟩)
  exact ⟨P, hP, fun s hs =>
    real_adjacentSingleton_intertwiningIntegral_ne_zero hij d hχ hχmem (hP s hs).2 hs, hden⟩

/-- A complex singleton swap presentation realizes the nonzero integral on the strict half-plane
and has a denominator that is entire in the coordinate difference. -/
theorem exists_complex_adjacentSingleton_strictPresentation_with_denominator
    (hij : j.val = i.val + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℂ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsAdjacentPresentationOnHalfPlane μ (fun k => (d k).exponent) P ∧
      (∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re → P.value s ≠ 0) ∧
      ∃ r : ℂ → ℂ, Differentiable ℂ r ∧ r ≠ 0 ∧ ∀ s, P.den s = r (s i - s j) := by
  let p := ComplexRankOneChart.weightParity (d i) (d j)
  have hd : Differentiable ℂ (ComplexRankOneMoments.chartRegularizer p) :=
    Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const _)
  obtain ⟨P, hP, hden⟩ := exists_adjacentPresentation_on_halfPlane hij μ (complexSingletonChar d) hχ
    hχmem (fun k => (d k).exponent) (ComplexRankOneMoments.chartRegularizer p)
    hd (fun _ => complex_chartRegularizer_ne_zero p)
    (fun s hs => by
      obtain ⟨A, hA, _⟩ :=
        exists_complex_adjacentSingleton_intertwiningIntegral_ne_zero hij d hχ hχmem μ s hs
      exact ⟨A, hA⟩)
    (fun f hflat k => by
      obtain ⟨G, hGd, hGs⟩ := exists_differentiable_complex_adjacentSwapIntegral d hχ hij μ f hflat k
      exact ⟨G, hGd, fun s hs => (hGs s hs).2⟩)
  exact ⟨P, hP, fun s hs =>
    complex_adjacentSingleton_intertwiningIntegral_ne_zero hij d hχ hχmem (hP s hs).2 hs, hden⟩

/-- One real singleton swap presentation realizes the nonzero integral throughout
the strict half-plane. -/
theorem exists_real_adjacentSingleton_strictPresentation (hij : j.val = i.val + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsAdjacentPresentationOnHalfPlane μ (fun k => (d k).exponent) P ∧
        ∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re → P.value s ≠ 0 := by
  obtain ⟨P, hP, hne, _⟩ :=
    exists_real_adjacentSingleton_strictPresentation_with_denominator hij d hχ hχmem μ
  exact ⟨P, hP, hne⟩

/-- One complex singleton swap presentation realizes the nonzero integral throughout
the strict half-plane. -/
theorem exists_complex_adjacentSingleton_strictPresentation (hij : j.val = i.val + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℂ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsAdjacentPresentationOnHalfPlane μ (fun k => (d k).exponent) P ∧
        ∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re → P.value s ≠ 0 := by
  obtain ⟨P, hP, hne, _⟩ :=
    exists_complex_adjacentSingleton_strictPresentation_with_denominator hij d hχ hχmem μ
  exact ⟨P, hP, hne⟩

end Langlands.NormalizedIntertwining.Archimedean
