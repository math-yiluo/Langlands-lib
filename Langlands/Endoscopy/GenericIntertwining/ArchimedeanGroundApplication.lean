import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGroundProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCrossingVolumes

/-! # The Whittaker equations with the real ground-field multiplier -/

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

/-- The real trace condition, with independent unit-volume tests on the negative rays. -/
structure RealNormalization (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0)
    (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (j : CompactLabel S) : Prop where
  trace : D.RealTrace a c hc j
  volume : ∀ α ∈ (labeling S).crossings (baseLabel S) j,
    B.ReferenceVolume r (S.rayExp (-α)) (S.rayExp α) 1 (D.blocks α)

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {x t : S.ComplexDual}

section Family

variable {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : σ.Space →L[ℂ] ℂ}
  (p : D.SplitPresentation q B r σ cells χ ω)

theorem RealTrace.byIntegral (h : D.RealTrace a c hc j) :
    (p.family 1 j).ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j) := by
  rw [h.groundProduct_eq]
  exact p.byIntegral 1 j

include p in
theorem RealNormalization.scale_one (u : D.RealNormalization B r a c hc j)
    {α : Dual ℝ S.splitPart} (ha : α ∈ (labeling S).crossings (baseLabel S) j) : q α = 1 :=
  (CrossingVolumes.unit u.volume).scale_eq p.walls p.scale ha

end Family

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)

include p h d hr

theorem RealTrace.whittaker_iff (τ : D.RealTrace a c hc j) (V : D.CrossingVolumes B r j)
    (hn : N.ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) ↔
      V.product = 1 := by
  rw [τ.groundProduct_eq] at hn
  rw [V.whittaker_iff p h d hr (k := 1) (by simp) hn e e']
  simp [constantProduct]

theorem RealTrace.exceptional_iff (τ : D.RealTrace a c hc j) (V : D.CrossingVolumes B r j)
    (hn : N.ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) ↔ V.product = 1 := by
  rw [τ.groundProduct_eq] at hn
  rw [V.exceptional_iff p h d hr (k := 1) (by simp) hn he hε e e']
  simp [constantProduct]

namespace RealNormalization

variable (u : D.RealNormalization B r a c hc j)

include u

theorem comparison :
    j.lift.IntegralComparison (onZero π) t (B.labelMeasure r j) (D.groundProduct a c hc j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  rw [u.trace.groundProduct_eq]
  apply p.comparison_of_symmetry h d hr
  exact fun α ha => by simp [u.scale_one p ha]

theorem whittaker (hn : N.ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  (u.trace.whittaker_iff p h d hr (CrossingVolumes.unit u.volume) hn e e').mpr
    (CrossingVolumes.product_unit u.volume)

theorem exceptional (hn : N.ByIntegral (B.labelMeasure r j) (D.groundProduct a c hc j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  (u.trace.exceptional_iff p h d hr (CrossingVolumes.unit u.volume) hn he hε e e').mpr
    (CrossingVolumes.product_unit u.volume)

end RealNormalization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum
