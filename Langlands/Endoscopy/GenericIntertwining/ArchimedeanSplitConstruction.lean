import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitTests

/-! # Pinned split operators and gallery steps from the root chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift RootFourier
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P T : ParabolicPair R} [MeasurableSpace G] [BorelSpace G]

namespace SplitRadical

variable {w : WeylLift P P} [MeasurableSpace w.domain] [BorelSpace w.domain]
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}

/-- One pinned family in each compact picture, with the comparison at every imaginary
parameter and the uncorrected equation on the reflecting hyperplane. -/
def PinnedComparison {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F]
    {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) (ψ : UnitaryAdditiveCharacter F)
    (μ : AdditiveHaarMeasure F) (w : WeylLift P P) [MeasurableSpace w.domain]
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ℓ : σ.Space →L[ℂ] ℂ)
    (A : GradedFactor) (r : ℝ) : Prop :=
  ∀ x, ∃ N : w.MeromorphicFamily σ x,
    N.ByIntegral (p.quotientMeasure μ w) (p.pinnedMultiplier A r) ∧
    ∀ ν : P.ComplexDual, (∀ X, (ν X).re = 0) →
      N.JacquetComparison ν (A.ratioAt (ν (p.wallVector r))) (p.cell μ) (p.cell μ)
        (p.character ψ) ℓ.toLinearMap ∧
      (ν p.H = 0 → p.PreservesJacquet ψ μ w σ ℓ ν (N.op ν))

set_option maxHeartbeats 1500000 in
theorem real_pinned {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|) :
    p.PinnedComparison (realScaledCharacter a) (realScaledMeasure c hc) w σ ℓ
      ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1 := by
  intro x
  have tests := p.real_reflected hP hw hu hi hℓ d hd b a c hc ha
  obtain ⟨N, hN⟩ := p.exists_pinned hP hw (r := 1) (by norm_num) hu hi
    (realScaledMeasure c hc) (.real a c hc (RealBlocks.singleCharacter d (by simp [hd]))) tests x
  refine ⟨N, hN, ?_⟩
  intro ν hν
  have hn := p.normalizedIntegral_of_byIntegral (realScaledMeasure c hc)
    (by norm_num : (0 : ℝ) < 1) (A := (RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) hν hN
  obtain ⟨Ω, Ω', he, he', h₀, h₀', eq⟩ :=
    p.real_imaginary h hP hw hu hi hℓ d hd b a c hc ha (hν p.H) hn
  exact ⟨⟨Ω, Ω', ⟨he, h₀⟩, ⟨he', h₀'⟩, hN.regular.at_imaginary hν, eq⟩,
    fun hz => p.real_regular h hP hw hu hi hℓ d hd b a c hc ha hz hn⟩

set_option maxHeartbeats 1500000 in
theorem complex_pinned {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖) :
    p.PinnedComparison (complexScaledCharacter a) (complexScaledMeasure c hc) w σ ℓ
      ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2 := by
  intro x
  have tests := p.complex_reflected hP hw hu hi hℓ d hd b a c hc ha
  obtain ⟨N, hN⟩ := p.exists_pinned hP hw (r := 2) (by norm_num) hu hi
    (complexScaledMeasure c hc) (.complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd]))) tests x
  refine ⟨N, hN, ?_⟩
  intro ν hν
  have hn := p.normalizedIntegral_of_byIntegral (complexScaledMeasure c hc)
    (by norm_num : (0 : ℝ) < 2) (A := (ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) hν hN
  obtain ⟨Ω, Ω', he, he', h₀, h₀', eq⟩ :=
    p.complex_imaginary h hP hw hu hi hℓ d hd b a c hc ha (hν p.H) hn
  exact ⟨⟨Ω, Ω', ⟨he, h₀⟩, ⟨he', h₀'⟩, hN.regular.at_imaginary hν, eq⟩,
    fun hz => p.complex_regular h hP hw hu hi hℓ d hd b a c hc ha hz hn⟩

end SplitRadical

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 1200000 in
theorem SplitWall.real_of_chart {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
    {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
    {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
    (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ)
    (η : Measure w.ambient.domain) :
    SplitWall R χ w.ambient (P.refinementCoefficient Q σ) ℓ.toLinearMap d' d' η
      ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩ (p.ambientAxis 1)
      (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure (realScaledMeasure c hc) w)) η) := by
  exact .real p hw hu hi hℓ d hd b a c hc ha
    (p.real_reflected s.minimal hw hu hi hℓ d hd b a c hc ha) s η

set_option maxHeartbeats 1200000 in
theorem SplitWall.complex_of_chart {P : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
    {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
    {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} {j d' : JacquetCell U}
    (p : SplitRadical ι Q) (hw : ι sl2Weyl = w.rep)
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : ℝ≥0) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ)
    (η : Measure w.ambient.domain) :
    SplitWall R χ w.ambient (P.refinementCoefficient Q σ) ℓ.toLinearMap d' d' η
      ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩ (p.ambientAxis 2)
      (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure (complexScaledMeasure c hc) w)) η) := by
  exact .complex p hw hu hi hℓ d hd b a c hc ha
    (p.complex_reflected s.minimal hw hu hi hℓ d hd b a c hc ha) s η

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
