import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation

/-!
# Adjacent presentations with their chart denominators

For a transposition of adjacent singleton blocks of `GL_n` over `ℝ` or `ℂ` with character
data, the unnormalized intertwining integral has a presentation whose denominator is the
reciprocal Gamma regularizer of the rank-one chart integral, evaluated at the difference of the
parameters. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape MeasureTheory
open RealSwapLandingRankOne (cotan)
open ComplexUnitary (chartCompact chartNormSq swapRadial)
open ComplexRankOneChart (weightParity)

variable {n : ℕ} {i j : Fin n}

/-- **Presentation for an adjacent transposition over `ℝ`.** For blocks of size one given by the
characters `sgn^{ε_k} |·|^{e_k}` of the data `d`, the operator `M((i j), π, ·)` has a presentation
with denominator `Γ(u/2)⁻¹ Γ((u+1)/2)⁻¹`, `u = s_i - s_j + e_i - e_j`. -/
theorem exists_real_adjacentPresentation_with_denominator (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsUnnormalizedPresentation μ (adjacentPerm i j) π P ∧
      ∀ s, P.den s = RealRankOneMoments.chartRegularizer
        (s i - s j + (d i).exponent - (d j).exponent) := by
  classical
  have hji : j ≠ i := by omega
  let u : (Fin n → ℂ) → ℂ := fun s => s i - s j + (d i).exponent - (d j).exponent
  have hu_diff : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu_diff.continuous)
  let s₀ : Fin n → ℂ := fun k => if k = i then 1 - (d i).exponent + (d j).exponent else 0
  have hs₀ : s₀ ∈ C := by
    change 0 < (s₀ i - s₀ j + (d i).exponent - (d j).exponent).re
    simp only [s₀, hji, ↓reduceIte]
    ring_nf
    simp
  have hA : ∀ s ∈ C, ∃ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s),
      IsIntertwiningIntegral μ (adjacentPerm i j) π s A :=
    fun s hs => exists_adjacentIntertwining hij (realSingletonChar d) hχ hχmem μ
      (real_integral_comp_mul μ) fun f g₀ => real_adjacent_dominated d hχ hij μ hs f g₀
  let A : ∀ s, InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) := fun s =>
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec : ∀ s ∈ C, IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    intro s hs
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den : (Fin n → ℂ) → ℂ := fun s => RealRankOneMoments.chartRegularizer (u s)
  have hden : Differentiable ℂ den :=
    RealRankOneMoments.differentiable_chartRegularizer.comp hu_diff
  have hden_ne : ∀ s ∈ C, den s ≠ 0 := fun s hs => real_chartRegularizer_ne_zero hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℝ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _ ((A s).1 (borelFlatWeight.shift (realSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_real_adjacentSwapIntegral d hχ hij μ
      (fun s => borelFlatWeight.shift (realSingletonChar d) hχ hχmem 0 s f)
      (fun s k' => by
        have h1 := congrFun (FlatWeight.kRestriction_shift (realSingletonChar d) borelFlatWeight
          hχ hχmem 0 s f) k'
        have h2 := congrFun (FlatWeight.kRestriction_shift (realSingletonChar d) borelFlatWeight
          hχ hχmem 0 0 f) k'
        exact h1.trans h2.symm)
      (compactToUnitary k)
    refine ⟨G, hGd, fun s hs => ?_⟩
    rw [(hGs s hs).2]
    congr 1
    rw [kRestriction_apply, ← ((hAspec s hs) _ _).2, toUnits_compactToUnitary]
    rfl
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := realSingletonChar d) (χ' := fun k => realSingletonChar d ((adjacentPerm i j)⁻¹ k))
    (h := borelFlatWeight) (h' := borelFlatWeight) (hχ := hχ) (hχmem := hχmem)
    (hχ' := fun k => hχ ((adjacentPerm i j)⁻¹ k)) (hχ'mem := fun k => hχmem _)
    (θ' := permutedParameter (adjacentPerm i j)) (fun k => differentiable_apply _) hC
    ⟨s₀, hs₀⟩ A hden hden_ne hG
  refine ⟨P, ⟨((d j).exponent - (d i).exponent).re, fun s hs => ?_⟩, congrFun hPden⟩
  have hsC : s ∈ C := by
    have h := hs _ (mem_permutationInversions_adjacentPerm hij)
    change 0 < (s i - s j + (d i).exponent - (d j).exponent).re
    simp only [Complex.sub_re, Complex.add_re] at h ⊢
    linarith
  refine ⟨?_, ?_⟩
  · change P.den s ≠ 0
    rw [hPden]
    exact hden_ne s hsC
  · rw [hPval s hsC]
    exact hAspec s hsC

/-- **Presentation for an adjacent transposition over `ℂ`.** For blocks of size one given by the
characters of the data `d`, the operator `M((i j), π, ·)` has a presentation with denominator
`Γ(u + p/2)⁻¹`, `u = s_i - s_j + e_i - e_j`, where `p` is the parity of the sum of the two
weights. -/
theorem exists_complex_adjacentPresentation_with_denominator (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℂ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      IsUnnormalizedPresentation μ (adjacentPerm i j) π P ∧
      ∀ s, P.den s = ComplexRankOneMoments.chartRegularizer (weightParity (d i) (d j))
        (s i - s j + (d i).exponent - (d j).exponent) := by
  classical
  have hji : j ≠ i := by omega
  let u : (Fin n → ℂ) → ℂ := fun s => s i - s j + (d i).exponent - (d j).exponent
  have hu_diff : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu_diff.continuous)
  let s₀ : Fin n → ℂ := fun k => if k = i then 1 - (d i).exponent + (d j).exponent else 0
  have hs₀ : s₀ ∈ C := by
    change 0 < (s₀ i - s₀ j + (d i).exponent - (d j).exponent).re
    simp only [s₀, hji, ↓reduceIte]
    ring_nf
    simp
  have hA : ∀ s ∈ C, ∃ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s),
      IsIntertwiningIntegral μ (adjacentPerm i j) π s A :=
    fun s hs => exists_adjacentIntertwining hij (complexSingletonChar d) hχ hχmem μ
      (complex_integral_comp_mul μ) fun f g₀ => complex_adjacent_dominated d hχ hij μ hs f g₀
  let A : ∀ s, InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) := fun s =>
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec : ∀ s ∈ C, IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    intro s hs
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den : (Fin n → ℂ) → ℂ := fun s =>
    ComplexRankOneMoments.chartRegularizer (weightParity (d i) (d j)) (u s)
  have hden : Differentiable ℂ den :=
    Complex.differentiable_one_div_Gamma.comp (hu_diff.add_const _)
  have hden_ne : ∀ s ∈ C, den s ≠ 0 := fun s hs => complex_chartRegularizer_ne_zero _ hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℂ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _
          ((A s).1 (borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_complex_adjacentSwapIntegral d hχ hij μ
      (fun s => borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)
      (fun s k' => by
        have h1 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 s f) k'
        have h2 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 0 f) k'
        exact h1.trans h2.symm)
      (compactToUnitary k)
    refine ⟨G, hGd, fun s hs => ?_⟩
    rw [(hGs s hs).2]
    congr 1
    rw [kRestriction_apply, ← ((hAspec s hs) _ _).2, toUnits_compactToUnitary]
    rfl
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := complexSingletonChar d) (χ' := fun k => complexSingletonChar d ((adjacentPerm i j)⁻¹ k))
    (h := borelFlatWeight) (h' := borelFlatWeight) (hχ := hχ) (hχmem := hχmem)
    (hχ' := fun k => hχ ((adjacentPerm i j)⁻¹ k)) (hχ'mem := fun k => hχmem _)
    (θ' := permutedParameter (adjacentPerm i j)) (fun k => differentiable_apply _) hC
    ⟨s₀, hs₀⟩ A hden hden_ne hG
  refine ⟨P, ⟨((d j).exponent - (d i).exponent).re, fun s hs => ?_⟩, congrFun hPden⟩
  have hsC : s ∈ C := by
    have h := hs _ (mem_permutationInversions_adjacentPerm hij)
    change 0 < (s i - s j + (d i).exponent - (d j).exponent).re
    simp only [Complex.sub_re, Complex.add_re] at h ⊢
    linarith
  refine ⟨?_, ?_⟩
  · change P.den s ≠ 0
    rw [hPden]
    exact hden_ne s hsC
  · rw [hPval s hsC]
    exact hAspec s hsC

end Langlands.NormalizedIntertwining.Archimedean
