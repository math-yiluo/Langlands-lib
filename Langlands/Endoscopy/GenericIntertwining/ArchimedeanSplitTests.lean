import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRealOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitComplexOrbit
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRescale
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIrreducibleContinuation

/-! # Reflected tests for split roots with the character measures -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {w : WeylLift P P}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace w.domain] [BorelSpace w.domain]

section Field

variable {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) (μ : AdditiveHaarMeasure F)
  {D : WallSpectrum} {c : ℝ≥0} {r : ℝ}

omit [MeasurableSpace G] [BorelSpace G] in
theorem quotientMeasure_scale (w : WeylLift P P) [MeasurableSpace w.domain] [BorelSpace w.domain]
    (hc : 0 < c) (he : D.volumeRatio = c) :
    p.quotientMeasure (μ.scale c hc) w = ENNReal.ofReal D.volumeRatio • p.quotientMeasure μ w := by
  rw [quotientMeasure, quotientMeasure, AdditiveHaarMeasure.scale_measure,
    Measure.map_smul _ (p.continuous_quotient w).measurable.aemeasurable,
    he, ENNReal.ofReal_coe_nnreal]
  rfl

/-- The product tests on every common line at the standard additive character. -/
def StandardTests (w : WeylLift P P) [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (D : WallSpectrum) (r : ℝ) : Prop :=
  ∀ (A : w.Continuation σ (p.quotientMeasure μ w))
    (B : w.inverseLift.Continuation (w.act σ) (p.quotientMeasure μ w.inverseLift))
    {l : ℂ → P.ComplexDual}, WeylLift.CommonLine A B (p.wallVector r) l →
      WeylLift.LineTests A B D.standard (p.wallVector r) l

set_option maxHeartbeats 1000000 in
/-- Construct both continuations and a common line, then transport the product tests
from the standard volume and use compact adjunction for the scaled measures. -/
theorem tests_of_standard [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hr : 0 < r) (hc : 0 < c) (he : D.volumeRatio = c)
    (tests : p.StandardTests μ w σ D r) :
    w.ReflectedTests σ (p.quotientMeasure (μ.scale c hc) w) D (p.wallVector r) := by
  have := p.finite_quotientMeasure μ hw
  have := p.finite_reverse μ hw
  have hη := w.inverseLift.measureLaw_of_right (μ := p.quotientMeasure μ w.inverseLift)
    (p.measure_right μ)
  let A := w.continuationOfIrreducible hi hu (p.law μ hw) w.hasOppositeRepresentatives
  let B := w.inverseLift.continuationOfIrreducible (w.act_isIrreducible hi)
    (fun g => hu (w.levi g)) hη w.inverseLift.hasOppositeRepresentatives
  obtain ⟨t, ht⟩ := WeylLift.exists_commonLine A B (p.wallVector_ne hr)
  have h : Wall.HasLineTests w σ (p.quotientMeasure (μ.scale c hc) w)
      (p.quotientMeasure (μ.scale c hc) w.inverseLift) D (p.wallVector r) := by
    rw [p.quotientMeasure_scale μ w hc he, p.quotientMeasure_scale μ w.inverseLift hc he]
    exact ⟨_, _, _, (tests A B ht).changeCharacter⟩
  obtain ⟨A', B', l, hl⟩ := h
  exact p.reflectedTests (μ.scale c hc) hP hw hr hu hl

end Field

set_option maxHeartbeats 800000 in
/-- The inner real tests with the self-dual measure for a scaled additive character. -/
theorem real_reflected {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hℓ : ℓ ≠ 0) (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|) :
    w.ReflectedTests σ (p.quotientMeasure (realScaledMeasure c hc) w)
      ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩ (p.wallVector 1) := by
  let : MeasurableSpace w.inverseLift.domain := borel _
  let : BorelSpace w.inverseLift.domain := ⟨rfl⟩
  apply p.tests_of_standard realStandardMeasure hP hw hu hi one_pos hc
  · simp [WallSpectrum.volumeRatio, WallBlock.volumeRatio, RealBlocks.singleCharacter,
      realRank, RealBlock.rank, ← ha, Real.sqrt_sq c.coe_nonneg]
  · intro A B l hl
    exact p.real_lineTests A B hP hw hu hi hℓ hd b hl

set_option maxHeartbeats 800000 in
/-- The inner complex tests with the self-dual measure for a scaled trace character. -/
theorem complex_reflected {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (hP : P.IsMinimal) (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (hℓ : ℓ ≠ 0) (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖) :
    w.ReflectedTests σ (p.quotientMeasure (complexScaledMeasure c hc) w)
      ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩ (p.wallVector 2) := by
  let : MeasurableSpace w.inverseLift.domain := borel _
  let : BorelSpace w.inverseLift.domain := ⟨rfl⟩
  apply p.tests_of_standard complexStandardMeasure hP hw hu hi (by norm_num) hc
  · simp [WallSpectrum.volumeRatio, WallBlock.volumeRatio, ComplexBlocks.singleCharacter, ha]
  · intro A B l hl
    exact p.complex_lineTests A B hP hw hu hi hℓ hd b hl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
