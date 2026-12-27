import Langlands.Endoscopy.GenericIntertwining.ArchimedeanReferenceVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitConstants

/-! # The volume and phase conditions in a split Whittaker comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module WeylLift WeylLift.CompactLabel Component _root_.MeasureTheory
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R}

namespace RootSpectrum

/-- Independent volume readings, required only on the inversion set. -/
structure CrossingVolumes (D : RootSpectrum S) (B : RootBases S) (r : ℝ≥0) (j : CompactLabel S) where
  value : Dual ℝ S.splitPart → ℝ≥0
  reference : ∀ α ∈ (labeling S).crossings (baseLabel S) j,
    B.ReferenceVolume r (S.rayExp (-α)) (S.rayExp α) (value α) (D.blocks α)

variable {j : CompactLabel S} {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0}
  {B : RootBases S} {r : ℝ≥0} {k : Dual ℝ S.splitPart → ℂˣ}

/-- Product of the constant multipliers in the normalized operator. -/
def constantProduct (k : Dual ℝ S.splitPart → ℂˣ) (j : CompactLabel S) : ℂ :=
  ∏ α ∈ (labeling S).crossings (baseLabel S) j, (k α : ℂ)

namespace CrossingVolumes

variable (V : D.CrossingVolumes B r j)

def product : ℂ := SplitPresentation.scaleProduct V.value j

/-- The volume tests with no correction at any crossing. -/
def unit (h : ∀ α ∈ (labeling S).crossings (baseLabel S) j,
    B.ReferenceVolume r (S.rayExp (-α)) (S.rayExp α) 1 (D.blocks α)) : D.CrossingVolumes B r j :=
  ⟨fun _ => 1, h⟩

theorem product_unit (h : ∀ α ∈ (labeling S).crossings (baseLabel S) j,
    B.ReferenceVolume r (S.rayExp (-α)) (S.rayExp α) 1 (D.blocks α)) :
    (unit h).product = 1 := by simp [product, unit, SplitPresentation.scaleProduct]

theorem norm_product : (‖V.product‖ : ℂ) = V.product := by
  unfold product SplitPresentation.scaleProduct
  rw [norm_prod, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun α _ => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (V.value α).coe_nonneg]

theorem eq_iff (hk : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ‖(k α : ℂ)‖ = 1) :
    V.product = constantProduct k j ↔ V.product = 1 ∧ constantProduct k j = 1 := by
  have hn : ‖constantProduct k j‖ = 1 := by
    rw [constantProduct, norm_prod]
    exact Finset.prod_eq_one hk
  constructor
  · intro e
    have hv := V.norm_product
    rw [e, hn, Complex.ofReal_one] at hv
    exact ⟨e.trans hv.symm, hv.symm⟩
  · exact fun h => h.1.trans h.2.symm

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {x t : S.ComplexDual}
  {cells : CompactLabel S → JacquetCell U}

section Walls

variable {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
  (s : D.SplitWalls q B r σ cells χ ω) (hr : r ≠ 0)

include V s hr

theorem scale_eq {α : Dual ℝ S.splitPart} (ha : α ∈ (labeling S).crossings (baseLabel S) j) :
    q α = V.value α :=
  s.scale_eq hr (((labeling S).chamber (baseLabel S)).subset
    (((labeling S).mem_crossings _ _).mp ha).1) (V.reference α ha)

theorem product_eq : V.product = SplitPresentation.scaleProduct q j := by
  exact Finset.prod_congr rfl fun α hα => by rw [V.scale_eq s hr hα]

end Walls

variable
  {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}

include V p

theorem comparison (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j) (k : Dual ℝ S.splitPart → ℂˣ) :
    j.lift.IntegralComparison (onZero π) t (B.labelMeasure r j) (D.pinnedProduct k j)
      (V.product / constantProduct k j) (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  rw [V.product_eq p.walls p.scale]
  exact p.comparison_constants h d hr k

theorem whittaker_iff (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j) (hk : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ‖(k α : ℂ)‖ = 1)
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) ↔
      V.product = 1 ∧ constantProduct k j = 1 := by
  rw [← V.eq_iff hk, V.product_eq p.walls p.scale]
  exact p.whittaker_iff_constants h d hr hn e e'

theorem exceptional_iff (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j) (hk : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ‖(k α : ℂ)‖ = 1)
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) ↔
      V.product = 1 ∧ constantProduct k j = 1 := by
  rw [← V.eq_iff hk, V.product_eq p.walls p.scale]
  exact p.exceptional_iff_constants h d hr hn he hε e e'

end CrossingVolumes
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
