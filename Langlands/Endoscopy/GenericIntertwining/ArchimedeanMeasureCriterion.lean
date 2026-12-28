import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitMeasure

/-! # The quotient measure detected by Whittaker comparison -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic _root_.MeasureTheory Module
open scoped NNReal

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open WeylLift WeylLift.CompactLabel Component

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {x t : S.ComplexDual} {U : Subgroup G} {χ : U →* ℂˣ}

namespace WeylLift

variable {w : WeylLift S T} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  [MeasurableSpace w.domain] [BorelSpace w.domain] {μ η : Measure w.domain}
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η]
  {f : S.ComplexDual → ℂ} {N : w.MeromorphicFamily σ x}

/-- The regular extension rescaled by the ratio of the requested measure to the initial one. -/
def MeromorphicFamily.forMeasure (N : w.MeromorphicFamily σ x) (μ η : Measure w.domain) :
    w.MeromorphicFamily σ x :=
  N.scale (isMeromorphicOn_const ((w.quotientScale η μ : ℝ) : ℂ))

theorem MeromorphicFamily.ByIntegral.forMeasure (h : N.ByIntegral μ f)
    (hμ : w.MeasureLaw μ) (hm : μ ≠ 0) (hη : w.MeasureLaw η) (hn : η ≠ 0) :
    (N.forMeasure μ η).ByIntegral η f := h.changeVolume hμ hm hη hn

variable [MeasurableSpace G] {a b : JacquetCell U} {ω : Dual ℂ σ.Space}

/-- For a fixed scalar and Jacquet families, comparison determines the exact measure. -/
theorem IntegralComparison.whittaker_iff_measure
    (h : w.IntegralComparison σ t μ f 1 a b χ ω) (ht : ∀ X, (t X).re = 0)
    (hμ : w.MeasureLaw μ) (hm : μ ≠ 0) (hη : w.MeasureLaw η) (hn : η ≠ 0)
    (hN : N.ByIntegral η f) {Ω Ω'} (e : EntireJacquet a χ σ ω Ω)
    (e' : EntireJacquet b χ (w.act σ) ω Ω') :
    w.WhittakerEquation σ t (N.op t) (Ω t) (Ω' (w.parameter t)) ↔ η = μ := by
  obtain ⟨hq, he⟩ := w.quotientScale_spec μ η hμ hm hη hn
  constructor
  · intro hw
    have hc := h.rescale (f := f) (k := 1) ht hq he (fun _ => (one_mul _).symm) hN
    have hd := (hc.whittaker_iff e e').mp hw
    simp only [one_mul, Complex.ofReal_eq_one] at hd
    have hd' : w.quotientScale μ η = 1 := NNReal.eq hd
    rw [he, hd', one_smul]
  · rintro rfl
    exact ((h hN).at_families e e').whittaker rfl

end WeylLift

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

private theorem change_nonzero {w w' : WeylLift S T} (e : w = w') {μ : Measure w.domain}
    (hn : μ ≠ 0) : changeMeasure e μ ≠ 0 := by
  subst w'
  exact hn

namespace RootSpectrum

theorem splitMeasure_spec (D : RootSpectrum S) (j : CompactLabel S) :
    j.lift.MeasureLaw (D.splitMeasure j) ∧ D.splitMeasure j ≠ 0 ∧
      IsFiniteMeasureOnCompacts (D.splitMeasure j) := by
  obtain ⟨hm,hf⟩ := D.unitMeasure_law Classical.ofNonempty one_ne_zero j
  refine ⟨hm, ?_, hf⟩
  exact change_nonzero (base_ratio j) ((D.unitBases Classical.ofNonempty 1).nonzero 1
    (baseLabel S).lift j.lift one_ne_zero)

namespace SplitPresentation

variable [MeasurableSpace G] [BorelSpace G] {j : CompactLabel S} {D : RootSpectrum S}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {cells : CompactLabel S → JacquetCell U} {π : HilbertRepresentation.{v,b} S.leviSubgroup}
  {ℓ : π.Space →L[ℂ] ℂ} (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} (τ : D.RealTrace a c hc j)
  {η : Measure j.lift.domain} [IsFiniteMeasureOnCompacts η] (hη : j.lift.MeasureLaw η) (hn : η ≠ 0)

include τ in
theorem splitIntegral :
    (p.unitSystem.atLabel j).ByIntegral (D.splitMeasure j) (D.groundProduct a c hc j) := by
  rw [← p.walls.charts.unitMeasure_eq B p.scale j]
  exact p.unitGroundIntegral τ

include τ hη hn in
theorem integralForMeasure :
    ((p.unitSystem.atLabel j).forMeasure (D.splitMeasure j) η).ByIntegral η
      (D.groundProduct a c hc j) := by
  obtain ⟨hl,hz,hf⟩ := D.splitMeasure_spec j
  exact (p.splitIntegral τ).forMeasure hl hz hη hn

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)

include p τ hη hn h d hr

theorem whittaker_iff_measure (hN : N.ByIntegral η (D.groundProduct a c hc j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) ↔
      η = D.splitMeasure j := by
  have hv : j.lift.IntegralComparison (onZero π) t (D.splitMeasure j) (D.groundProduct a c hc j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
    rw [← p.walls.charts.unitMeasure_eq B p.scale j]
    exact p.unitGroundComparison τ h d hr
  obtain ⟨hl,hz,hf⟩ := D.splitMeasure_spec j
  exact hv.whittaker_iff_measure d.imaginary hl hz hη hn hN e e'

theorem exceptional_iff_measure (hN : N.ByIntegral η (D.groundProduct a c hc j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) ↔ η = D.splitMeasure j :=
  p.whittaker_iff_measure τ hη hn h d hr hN ((p.translations _ _ he).left_entire he hε e) e'

end SplitPresentation
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
