import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMeasureCriterion
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFieldQuotient

/-! # The split normalization in arbitrary inversion coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module WeylLift WeylLift.CompactLabel Component
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {j : CompactLabel S} {ι : Type*} [Fintype ι]

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

namespace RootBases

private theorem change_rootVolume (B : RootBases S) (r : ℝ≥0) (v : WeylLift S T)
    {w w' : WeylLift S T} (e : w = w') :
    changeMeasure e (B.rootVolume r v w) = B.rootVolume r v w' := by
  subst w'
  rfl

theorem labelMeasure_eq_rootVolume (B : RootBases S) (r : ℝ≥0) (j : CompactLabel S) :
    B.labelMeasure r j = B.rootVolume r j.lift j.lift :=
  B.change_rootVolume r j.lift (base_ratio j)

/-- Wall volumes times the inverse absolute determinant of the transported root basis in `A`. -/
def splitCoordinateScale (B : RootBases S) (q : Dual ℝ S.splitPart → ℝ≥0) (j : CompactLabel S)
    (A : Basis ι ℝ j.lift.reverseSpace) : ℝ≥0 :=
  (∏ α ∈ (labeling S).crossings (baseLabel S) j, q α) *
    (B.coordinateRatio j.lift j.lift A).toNNReal

theorem coe_splitCoordinateScale (B : RootBases S) (q : Dual ℝ S.splitPart → ℝ≥0)
    (j : CompactLabel S) (A : Basis ι ℝ j.lift.reverseSpace) :
    (B.splitCoordinateScale q j A : ℝ) =
      (∏ α ∈ (labeling S).crossings (baseLabel S) j, (q α : ℝ)) *
        B.coordinateRatio j.lift j.lift A := by
  rw [splitCoordinateScale, NNReal.coe_mul, NNReal.coe_prod,
    Real.coe_toNNReal _ (B.coordinateRatio_pos j.lift j.lift A).le]

end RootBases

namespace RootSpectrum

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {cells : CompactLabel S → JacquetCell U} {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0}
  {B : RootBases S} {r : ℝ≥0} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} (A : Basis ι ℝ j.lift.reverseSpace)

theorem SplitWalls.splitMeasure_coordinates (h : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0) :
    D.splitMeasure j = B.splitCoordinateScale q j A • j.lift.coordinateQuotient A r := by
  rw [h.splitMeasure_eq hr, B.labelMeasure_eq_rootVolume,
    B.rootVolume_eq_smul_coordinateQuotient r j.lift j.lift A,
    RootBases.splitCoordinateScale, mul_smul]
  rfl

theorem SplitWalls.splitCoordinateScale_pos (h : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0) :
    0 < B.splitCoordinateScale q j A := by
  apply pos_iff_ne_zero.mpr
  intro hz
  apply (D.splitMeasure_spec j).2.1
  rw [h.splitMeasure_coordinates A hr, hz, zero_smul]

namespace SplitPresentation

variable {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} (τ : D.RealTrace a c hc j)
  [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {x t : S.ComplexDual}
  {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)
  (k : ℂˣ)

include p τ h d hr

theorem whittaker_iff_coordinateScale
    (hN : N.ByIntegral (j.lift.coordinateQuotient A r) (fun z => (k : ℂ) * D.groundProduct a c hc j z))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) ↔
      ((B.splitCoordinateScale q j A : ℝ) : ℂ) = (k : ℂ) := by
  have hm := p.walls.splitMeasure_coordinates A p.scale
  rw [← p.walls.charts.unitMeasure_eq B p.scale j] at hm
  have hv := IntegralComparison.rescale (p.unitGroundComparison τ h d hr)
    (k := (k : ℂ)⁻¹) d.imaginary
    (p.walls.splitCoordinateScale_pos A p.scale) hm
    (f := fun z => (k : ℂ) * D.groundProduct a c hc j z)
    (fun z => (inv_mul_cancel_left₀ k.ne_zero _).symm) hN
  rw [hv.whittaker_iff e e', one_mul, inv_mul_eq_one₀ k.ne_zero, eq_comm]

theorem exceptional_iff_coordinateScale
    (hN : N.ByIntegral (j.lift.coordinateQuotient A r) (fun z => (k : ℂ) * D.groundProduct a c hc j z))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) ↔
      ((B.splitCoordinateScale q j A : ℝ) : ℂ) = (k : ℂ) :=
  p.whittaker_iff_coordinateScale A τ h d hr k hN ((p.translations _ _ he).left_entire he hε e) e'

end SplitPresentation
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
