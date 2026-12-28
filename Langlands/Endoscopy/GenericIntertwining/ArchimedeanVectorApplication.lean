import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGroundApplication
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanVectorVolume

/-! # Ground-field Whittaker comparison from explicit root vectors -/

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
  {B : RootBases S} {r : ℝ≥0} {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c}

/-- Unit volume witnessed on each negative crossed ray by one real or two complex parameters. -/
def UnitVectors (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0) (j : CompactLabel S) : Prop :=
  ∀ α ∈ (labeling S).crossings (baseLabel S) j,
    B.VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) 1 (D.blocks α)

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {x t : S.ComplexDual}

theorem SplitWalls.unitVectors_iff {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
    {ω : Dual ℂ σ.Space} (s : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0) :
    D.UnitVectors B r j ↔ ∀ α ∈ (labeling S).crossings (baseLabel S) j, q α = 1 := by
  unfold UnitVectors
  refine forall_congr' fun α => forall_congr' fun hα => s.vectorVolume_iff hr ?_
  exact ((labeling S).chamber _).subset (((labeling S).mem_crossings _ _).mp hα).1

namespace UnitVectors

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)
  (τ : D.RealTrace a c hc j) (u : D.UnitVectors B r j)

omit [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup] in
include p u in
theorem scale_one (α : Dual ℝ S.splitPart) (ha : α ∈ (labeling S).crossings (baseLabel S) j) :
    ((q α : ℝ) : ℂ) = ((1 : Dual ℝ S.splitPart → ℂˣ) α : ℂ) := by
  simp [(p.walls.unitVectors_iff p.scale).mp u α ha]

include p h d hr τ u

theorem comparison :
    j.lift.IntegralComparison (onZero π) t (B.labelMeasure r j) (D.groundProduct a c hc j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  rw [τ.groundProduct_eq]
  exact p.comparison_of_symmetry h d hr (u.scale_one p)

theorem whittaker (hn : N.ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) := by
  rw [τ.groundProduct_eq] at hn
  exact p.whittaker_of_symmetry h d hr (u.scale_one p) hn e e'

theorem exceptional (hn : N.ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) := by
  rw [τ.groundProduct_eq] at hn
  exact p.exceptional_of_symmetry h d hr (u.scale_one p) hn he hε e e'

end UnitVectors
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum
