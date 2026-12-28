import Langlands.Endoscopy.GenericIntertwining.ArchimedeanBasisTransfer
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanUnitBases

/-! # The split comparison with a constructed quotient measure -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum

open Langlands.RealReductive Module WeylLift WeylLift.CompactLabel Component _root_.MeasureTheory
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {j : CompactLabel S} {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0}
  {B : RootBases S} {r : ℝ≥0}

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

/-- The quotient measure computed with unit volumes on the crossed negative rays. -/
def unitMeasure (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0) (j : CompactLabel S) :
    Measure j.lift.domain := (D.unitBases B r).labelMeasure r j

theorem unitMeasure_law (D : RootSpectrum S) (B : RootBases S) (hr : r ≠ 0) (j : CompactLabel S) :
    j.lift.MeasureLaw (D.unitMeasure B r j) ∧ IsFiniteMeasureOnCompacts (D.unitMeasure B r j) :=
  (D.unitBases B r).labelMeasure_law hr j

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {x t : S.ComplexDual}

section

variable {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}

theorem SplitCharts.presentation (s : D.SplitCharts σ cells χ ℓ.toLinearMap)
    (hr : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hℓ : ℓ ≠ 0) (hp : S.IsMinimal)
    (hc : B.CartanPaired) (tests : D.WallTests B r σ)
    (hg : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ)
    (hm : ∀ i j, (labeling S).pos i = (labeling S).pos j → TranslatedCells i j (cells i) (cells j)) :
    D.SplitPresentation (D.volumeScale B r) B r σ cells χ ℓ :=
  (s.walls B hr).presentation hr hi hu hℓ hp hc tests hg hm

namespace SplitPresentation

variable (p : D.SplitPresentation q B r σ cells χ ℓ)

/-- Only the original bases enter the ambient product tests. -/
def unitNormalization : Normalization (RootBases.integral (D.unitBases B r) p.scale
    p.irreducible p.unitary D.multiplier) :=
  RootBases.changeBases (D.unitBases B r) p.scale
    (D.system_of_tests B p.scale p.irreducible p.unitary p.cartan p.axes p.tests).normalization

/-- Apply the shifted epsilon factors after the change of measure. -/
def unitSystem : DirectionSystem σ :=
  D.pinnedSystem 1 (D.unitBases B r) p.scale p.irreducible p.unitary p.unitNormalization

set_option maxHeartbeats 1000000 in
theorem unitByIntegral (j : CompactLabel S) :
    (p.unitSystem.atLabel j).ByIntegral (D.unitMeasure B r j) (D.pinnedProduct 1 j) :=
  p.unitSystem.byIntegral_atLabel j

include p in
set_option maxHeartbeats 1400000 in
theorem unitComparison (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hs : D.StableAt (baseLabel S) j t) :
    j.lift.IntegralComparison σ t (D.unitMeasure B r j) (D.pinnedProduct 1 j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  let C := D.unitBases B r
  have s := p.walls.charts
  have hw := (s.walls C p.scale).comparisons 1 h ht p.scale p.irreducible p.unitary
    p.unitNormalization
  have he := hw.atLabel h p.unitary p.irreducible ht p.nonzero p.minimal p.generic p.translations j
  have hq (α) (ha : α ∈ (labeling S).crossings (baseLabel S) j) :
      ((D.volumeScale C r α : ℝ) : ℂ) = ((1 : Dual ℝ S.splitPart → ℂˣ) α : ℂ) := by
    simp [C, s.scale_one B p.scale j α ha]
  rw [hs.splitWeight_one ht hq] at he
  obtain ⟨hm, hf⟩ := D.unitMeasure_law B p.scale j
  intro y M hM
  exact he.of_integral (p.unitByIntegral j) hm p.unitary ht hM

end SplitPresentation
end

namespace SplitPresentation

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} (τ : D.RealTrace a c hc j)

include τ in
theorem unitGroundIntegral :
    (p.unitSystem.atLabel j).ByIntegral (D.unitMeasure B r j) (D.groundProduct a c hc j) := by
  rw [τ.groundProduct_eq]
  exact p.unitByIntegral j

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)

include p τ h d hr

theorem unitGroundComparison :
    j.lift.IntegralComparison (onZero π) t (D.unitMeasure B r j) (D.groundProduct a c hc j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  rw [τ.groundProduct_eq]
  exact p.unitComparison h d.imaginary (p.stable_of_symmetry d.scalar hr)

theorem unitWhittaker (hn : N.ByIntegral (D.unitMeasure B r j) (D.groundProduct a c hc j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  ((p.unitGroundComparison τ h d hr hn).at_families e e').whittaker rfl

theorem unitExceptional (hn : N.ByIntegral (D.unitMeasure B r j) (D.groundProduct a c hc j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  p.unitWhittaker τ h d hr hn ((p.translations _ _ he).left_entire he hε e) e'

end SplitPresentation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum
