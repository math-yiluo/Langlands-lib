import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation

/-! # Real adjacent presentations on the convergence half-plane -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open BlockShape MeasureTheory Set
open RealSwapLandingRankOne (cotan)
open ComplexUnitary (chartCompact chartNormSq swapRadial)
open ComplexRankOneChart (weightParity)

variable {n : ℕ} {i j : Fin n}

/-- A real singleton swap has a presentation with a chosen entire regularizer
of its angle integrals, provided it is nonzero on the convergence half-plane. -/
theorem exists_real_adjacentHalfPlanePresentation_of_angleIntegral
    (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℝ) (r : ℂ → ℂ) (hr : Differentiable ℂ r)
    (hrne : ∀ u, 0 < u.re → r u ≠ 0)
    (hangle : ∀ (f : inducedKFinite π 0) (k : Matrix.unitaryGroup (Fin n) ℝ),
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ u, 0 < u.re →
        let W := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
          f.val (blockRotation n i θ * Unitary.toUnits k)
        IntegrableOn W (Ioo 0 Real.pi) ∧ H u = r u * ∫ θ in Ioo 0 Real.pi, W θ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      (∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re →
        P.IsRegularAt s ∧ IsIntertwiningIntegral μ (adjacentPerm i j) π s (P.value s)) ∧
        P.den = fun s => r (s i - s j + (d i).exponent - (d j).exponent) := by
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
  let den : (Fin n → ℂ) → ℂ := fun s => r (u s)
  have hden : Differentiable ℂ den := hr.comp hu_diff
  have hden_ne : ∀ s ∈ C, den s ≠ 0 := fun s hs => hrne (u s) hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℝ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _ ((A s).1 (borelFlatWeight.shift (realSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    let flat (s : Fin n → ℂ) := borelFlatWeight.shift (realSingletonChar d) hχ hχmem 0 s f
    have hself : flat 0 = f := FlatWeight.shift_self (realSingletonChar d) borelFlatWeight
      hχ hχmem 0 f
    have hflat (s : Fin n → ℂ) (k' : unitaryCompact ℝ n) :
        (flat s).val k'.val = (flat 0).val k'.val := by
      rw [hself]
      exact congrFun (FlatWeight.kRestriction_shift (realSingletonChar d) borelFlatWeight
        hχ hχmem 0 s f) k'
    obtain ⟨H, hHd, hHe⟩ := hangle f (compactToUnitary k)
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_real_adjacentSwapIntegral_of_angleIntegral
      d hχ hij μ flat hflat (compactToUnitary k) r hHd (by simpa only [hself] using hHe)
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
  refine ⟨P, fun s hs => ?_, hPden⟩
  have hsC : s ∈ C := hs
  refine ⟨?_, ?_⟩
  · change P.den s ≠ 0
    rw [hPden]
    exact hden_ne s hsC
  · rw [hPval s hsC]
    exact hAspec s hsC

end Langlands.NormalizedIntertwining.Archimedean
