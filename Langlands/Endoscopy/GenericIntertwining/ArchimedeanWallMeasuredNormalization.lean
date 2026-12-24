import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCartanVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRescale

/-! # Reduction of normalization for prescribed wall volumes to the standard character -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open _root_.MeasureTheory _root_.MeasureTheory.Measure

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q}

/-- Unnormalized tests for a specified pair of quotient measures. -/
def HasLineTests (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain) (D : WallSpectrum)
    (H : P.splitPart) : Prop :=
  ∃ (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η), ∃ p,
    WeylLift.LineTests A B D H p

/-- A normalized pair for continuations of the two specified integrals. -/
def HasNormalization (w : WeylLift P Q) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    [MeasurableSpace w.domain] [MeasurableSpace w.inverseLift.domain]
    (μ : Measure w.domain) (η : Measure w.inverseLift.domain) (D : WallSpectrum)
    (H : P.splitPart) (hσ : σ.IsUnitary) : Prop :=
  ∃ (A : w.Continuation σ μ) (B : w.inverseLift.Continuation (w.act σ) η), ∃ hf hb U V,
    NormalizedPair (H := H) A B D hσ hf hb U V

namespace Refines

variable {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {H : P.splitPart}
  {T : ParabolicPair L.zeroLevi} (h : Refines Q L T) (h' : Refines P L T.oppositePair)
  (hw : w.rep = 1) [MeasurableSpace T.nilradicalSubgroup] [BorelSpace T.nilradicalSubgroup]
  [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  (hσ : σ.IsUnitary) (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
  (hH : H ≠ 0) (hT : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸))
  {α : Module.Dual ℝ P.splitPart} (hd : P.IsTraceDual α H)
  (hi : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)

include ha hH hT hd hi

set_option maxHeartbeats 1000000 in
theorem normalize_scaled (μ₀ : Measure T.nilradicalSubgroup) [IsHaarMeasure μ₀] (D : WallSpectrum)
    (tests : HasLineTests w σ (h.quotientMeasure h' hw μ₀) (h.reverseMeasure h' hw μ₀)
      D.standard H) :
    HasNormalization w σ (h.quotientMeasure h' hw (ENNReal.ofReal D.volumeRatio • μ₀))
      (h.reverseMeasure h' hw (ENNReal.ofReal D.volumeRatio • μ₀)) D H hσ := by
  let ν := ENNReal.ofReal D.volumeRatio • μ₀
  have : IsHaarMeasure ν := IsHaarMeasure.smul μ₀
    (ENNReal.ofReal_pos.mpr D.volumeRatio_pos).ne' ENNReal.ofReal_ne_top
  have := h.finiteOnCompacts h' hw ν
  have := h.finiteOnCompacts_reverse h' hw ν
  have t : HasLineTests w σ (h.quotientMeasure h' hw ν) (h.reverseMeasure h' hw ν) D H := by
    obtain ⟨A, B, p, ht⟩ := tests
    unfold ν quotientMeasure reverseMeasure
    rw [Measure.map_smul _ (h.quotientHomeo h' hw).measurable.aemeasurable,
      Measure.map_smul _ (h.reverseHomeo h' hw).measurable.aemeasurable]
    exact ⟨_, _, p, ht.changeCharacter⟩
  obtain ⟨A, B, p, ht⟩ := t
  exact ⟨A, B, ht.normalize (h.measuredChart h' hw ν hT) hw hσ ha (h.measureLaw h' hw ν)
    (h.measureLaw_reverse h' hw ν) hH hd hi⟩

variable [MeasurableSpace T.oppositePair.nilradicalSubgroup]
  [BorelSpace T.oppositePair.nilradicalSubgroup]

set_option maxHeartbeats 1000000 in
theorem normalize_exp {d : ℕ} (e : Module.Basis (Fin d) ℝ T.nilradical)
    (D : WallSpectrum) (s : ℝ) (hs : 0 < s)
    (tests : HasLineTests w σ (h.quotientMeasure h' hw (ENNReal.ofReal s • expVolume T e))
      (h'.quotientMeasure h.twice (inverse_rep hw)
        (ENNReal.ofReal s • expVolume T.oppositePair (cartanBasis T e))) D.standard H) :
    HasNormalization w σ
      (h.quotientMeasure h' hw (ENNReal.ofReal (D.volumeRatio * s) • expVolume T e))
      (h'.quotientMeasure h.twice (inverse_rep hw)
        (ENNReal.ofReal (D.volumeRatio * s) • expVolume T.oppositePair (cartanBasis T e))) D H hσ := by
  have := expVolume_haar T e
  have : IsHaarMeasure (ENNReal.ofReal s • expVolume T e) := IsHaarMeasure.smul _
    (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
  rw [← h.reverse_expVolume h' hw e] at tests ⊢
  rw [ENNReal.ofReal_mul D.volumeRatio_pos.le, mul_smul]
  exact h.normalize_scaled h' hw hσ ha hH hT hd hi _ D tests

open WallSpectrum

set_option maxHeartbeats 1000000 in
theorem normalize_real (a : ℝˣ) (c : NNReal) (hc : 0 < c) (xs : List (ℕ+ × RealBlocks))
    (e : Module.Basis (Fin (realDimension xs)) ℝ T.nilradical)
    (tests : HasLineTests w σ (h.quotientMeasure h' hw (expVolume T e))
      (h'.quotientMeasure h.twice (inverse_rep hw) (expVolume T.oppositePair (cartanBasis T e)))
      (real 1 1 one_pos xs) H) :
    HasNormalization w σ
      (h.quotientMeasure h' hw (ENNReal.ofReal (Real.sqrt |a.val| ^ realDimension xs) •
        expVolume T e))
      (h'.quotientMeasure h.twice (inverse_rep hw)
        (ENNReal.ofReal (Real.sqrt |a.val| ^ realDimension xs) •
          expVolume T.oppositePair (cartanBasis T e))) (real a c hc xs) H hσ := by
  have he : (real a c hc xs).standard = real 1 1 one_pos xs := by
    simp only [standard, real, List.map_map]
    rfl
  have hn := h.normalize_exp h' hw hσ ha hH hT hd hi e (real a c hc xs) 1 one_pos
  rw [he, ENNReal.ofReal_one, one_smul, one_smul, real_volumeRatio, mul_one] at hn
  exact hn tests

set_option maxHeartbeats 1000000 in
theorem normalize_complex (a : ℂˣ) (c : NNReal) (hc : 0 < c) (xs : List (ℕ+ × ComplexBlocks))
    (e : Module.Basis (Fin (2 * complexDimension xs)) ℝ T.nilradical)
    (tests : HasLineTests w σ
      (h.quotientMeasure h' hw (ENNReal.ofReal (2 ^ complexDimension xs) • expVolume T e))
      (h'.quotientMeasure h.twice (inverse_rep hw)
        (ENNReal.ofReal (2 ^ complexDimension xs) • expVolume T.oppositePair (cartanBasis T e)))
      (complex 1 1 one_pos xs) H) :
    HasNormalization w σ
      (h.quotientMeasure h' hw (ENNReal.ofReal ((2 * ‖a.val‖) ^ complexDimension xs) •
        expVolume T e))
      (h'.quotientMeasure h.twice (inverse_rep hw)
        (ENNReal.ofReal ((2 * ‖a.val‖) ^ complexDimension xs) •
          expVolume T.oppositePair (cartanBasis T e))) (complex a c hc xs) H hσ := by
  have he : (complex a c hc xs).standard = complex 1 1 one_pos xs := by
    simp only [standard, complex, List.map_map]
    rfl
  have hn := h.normalize_exp h' hw hσ ha hH hT hd hi e (complex a c hc xs)
    (2 ^ complexDimension xs) (by positivity)
  rw [he, complex_volumeRatio, mul_comm (‖a.val‖ ^ complexDimension xs), ← mul_pow] at hn
  exact hn tests

end Refines

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
