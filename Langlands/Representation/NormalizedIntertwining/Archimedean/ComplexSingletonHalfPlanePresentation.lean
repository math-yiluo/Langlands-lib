import Batteries.Tactic.OpenPrivate
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap

/-! # Angular-weight denominators for complex singleton intertwiners -/

noncomputable section

open MeasureTheory Set
open scoped TensorProduct Matrix.Norms.Operator Manifold NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open ComplexUnitary (chartCompact swapRadial)
open ComplexRankOneChart (diagonalCircle)
open ComplexRankOneMoments (chartRegularizer)
open RealBlockFourierFinite (expMode expMode_add)

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}

open private exists_differentiable_complex_adjacentSwapIntegral_of_weight from Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap

/-- The complex singleton swap agrees with the integral on the strict half-plane
and has the reciprocal Gamma denominator indexed by the full character weight difference. -/
theorem exists_complex_adjacentHalfPlanePresentation_of_weight (hij : j.val = i.val + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (complexSingletonChar d a x : ℂ)) ∈ (π a).space)
    (μ : AdditiveHaarMeasure ℂ) :
    ∃ P : MeromorphicFamily π (permutedBlocks (adjacentPerm i j) π) id
        (permutedParameter (adjacentPerm i j)),
      (∀ s : Fin n → ℂ, 0 < (s i - s j + (d i).exponent - (d j).exponent).re →
        P.IsRegularAt s ∧ IsIntertwiningIntegral μ (adjacentPerm i j) π s (P.value s)) ∧
        P.den = fun s => chartRegularizer ((d i).weight - (d j).weight).natAbs
          (s i - s j + (d i).exponent - (d j).exponent) := by
  classical
  have hji : j ≠ i := by omega
  let u : (Fin n → ℂ) → ℂ := fun s => s i - s j + (d i).exponent - (d j).exponent
  have hu : Differentiable ℂ u :=
    (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _
  let C : Set (Fin n → ℂ) := {s | 0 < (u s).re}
  have hC : IsOpen C := isOpen_lt continuous_const (Complex.continuous_re.comp hu.continuous)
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
      (complex_integral_comp_mul μ) fun f g => complex_adjacent_dominated d hχ hij μ hs f g
  let A (s : Fin n → ℂ) : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
      (permutedParameter (adjacentPerm i j) s) :=
    if hs : s ∈ C then (hA s hs).choose else 0
  have hAspec (s : Fin n → ℂ) (hs : s ∈ C) : IsIntertwiningIntegral μ (adjacentPerm i j) π s (A s) := by
    simp only [A, hs, ↓reduceDIte]
    exact (hA s hs).choose_spec
  let den (s : Fin n → ℂ) := chartRegularizer ((d i).weight - (d j).weight).natAbs (u s)
  have hden : Differentiable ℂ den :=
    Complex.differentiable_one_div_Gamma.comp (hu.add_const _)
  have hden_ne (s : Fin n → ℂ) (hs : s ∈ C) : den s ≠ 0 :=
    complex_chartRegularizer_ne_zero _ hs
  have hG : ∀ (f : inducedKFinite π 0) (k : unitaryCompact ℂ n), ∃ G : (Fin n → ℂ) → ℂ,
      Differentiable ℂ G ∧ ∀ s ∈ C, G s = den s *
        kRestriction _ ((A s).1 (borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)) k := by
    intro f k
    obtain ⟨G, hGd, hGs⟩ := exists_differentiable_complex_adjacentSwapIntegral_of_weight d hχ hij μ
      (fun s => borelFlatWeight.shift (complexSingletonChar d) hχ hχmem 0 s f)
      (fun s k' => by
        have h1 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 s f) k'
        have h2 := congrFun (FlatWeight.kRestriction_shift (complexSingletonChar d)
          borelFlatWeight hχ hχmem 0 0 f) k'
        exact h1.trans h2.symm)
      (compactToUnitary k)
    refine ⟨G, hGd, fun s hs => ?_⟩
    rw [hGs s hs]
    congr 1
    rw [kRestriction_apply, ← ((hAspec s hs) _ _).2, toUnits_compactToUnitary]
    rfl
  obtain ⟨P, hPden, hPval⟩ := exists_meromorphicFamily_of_continuation
    (χ := complexSingletonChar d) (χ' := fun k => complexSingletonChar d ((adjacentPerm i j)⁻¹ k))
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
