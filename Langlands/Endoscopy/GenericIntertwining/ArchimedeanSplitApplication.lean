import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayTransport

/-! # Whittaker equations for split galleries with matching normalizations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory WeylLift WeylLift.CompactLabel
open scoped NNReal

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S P : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {t x : S.ComplexDual} {j : CompactLabel S} {U : Subgroup G} {χ : U →* ℂˣ}

private local instance (w : WeylLift S P) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S P) : BorelSpace w.domain := ⟨rfl⟩

namespace WeylLift

variable {w w' : WeylLift S P} {μ : Measure w.domain} {f : S.ComplexDual → ℂ}

def changeMeasure (h : w = w') (μ : Measure w.domain) : Measure w'.domain := h ▸ μ

theorem changeMeasure_law (e : w = w') (h : w.MeasureLaw μ) [IsFiniteMeasureOnCompacts μ] :
    w'.MeasureLaw (changeMeasure e μ) ∧ IsFiniteMeasureOnCompacts (changeMeasure e μ) := by
  subst w'
  exact ⟨h, inferInstanceAs (IsFiniteMeasureOnCompacts μ)⟩

theorem MeromorphicFamily.ByIntegral.changeLift {N : w.MeromorphicFamily σ 0}
    (h : N.ByIntegral μ f) (e : w = w') : (N.changeLift e).ByIntegral (changeMeasure e μ) f := by
  subst w'
  exact h

variable [MeasurableSpace G] {a b : JacquetCell U} {ω : Module.Dual ℂ σ.Space} {c : ℂ}

/-- At an imaginary parameter the comparison is independent of the chosen
continuations and compact picture for the same measure and multiplier. -/
theorem MeromorphicFamily.JacquetComparison.of_integral [IsFiniteMeasureOnCompacts μ]
    {N : w.MeromorphicFamily σ x} (h : N.JacquetComparison t c a b χ ω)
    (hn : N.ByIntegral μ f) (hμ : w.MeasureLaw μ) (hu : σ.IsUnitary)
    (ht : ∀ X, (t X).re = 0) : w.IntegralComparison σ t μ f c a b χ ω := by
  intro y M hm
  obtain ⟨Ω, Ω', e, e', hc⟩ := h.rebase y
  obtain ⟨_,_,_,hJ,hN⟩ := hn.rebase y
  obtain ⟨_,_,_,hK,hM⟩ := hm
  have he : M.op t = (N.rebase y).op t := hM.unique hN hu hμ w.hasOppositeRepresentatives
    hK hJ isOpen_univ Set.univ_nonempty (fun _ _ => rfl)
    ⟨hM.regular.mem t ht, hN.regular.mem t ht⟩
  refine ⟨Ω, Ω', e, e', hM.regular.at_imaginary ht, ?_⟩
  rw [he]
  exact hc.equation

end WeylLift

/-- Quotient measure for the original lift, with the identity source label. -/
def RootBases.labelMeasure (B : RootBases S) (r : ℝ≥0) (j : CompactLabel S) : Measure j.lift.domain :=
  changeMeasure (base_ratio j) (B.quotient r (baseLabel S).lift j.lift)

theorem RootBases.labelMeasure_law (B : RootBases S) {r : ℝ≥0} (hr : r ≠ 0) (j : CompactLabel S) :
    j.lift.MeasureLaw (B.labelMeasure r j) ∧ IsFiniteMeasureOnCompacts (B.labelMeasure r j) := by
  have := B.finite r (baseLabel S).lift j.lift hr
  exact changeMeasure_law (base_ratio j) (B.measureLaw r (baseLabel S).lift j.lift hr)

theorem WeylLift.CompactLabel.DirectionSystem.byIntegral_atLabel
    (A : DirectionSystem σ) (j : CompactLabel S) :
    (A.atLabel j).ByIntegral (A.bases.labelMeasure A.scale j)
      (fun z => ∏ α ∈ (labeling S).crossings (baseLabel S) j, A.factor α z) := by
  have he : directionMultiplier A.factor (baseLabel S) j =
      (fun z => ∏ α ∈ (labeling S).crossings (baseLabel S) j, A.factor α z) :=
    funext fun z => directionMultiplier_apply A.factor (baseLabel S) j z
  rw [← he]
  exact MeromorphicFamily.ByIntegral.changeLift (σ := σ) (A.integral (baseLabel S) j) (base_ratio j)

namespace RootSpectrum

variable {D : RootSpectrum S} {k : Module.Dual ℝ S.splitPart → ℂˣ}
  {q : Module.Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}

def pinnedProduct (D : RootSpectrum S) (k : Module.Dual ℝ S.splitPart → ℂˣ)
    (j : CompactLabel S) (z : S.ComplexDual) : ℂ :=
  ∏ α ∈ (labeling S).crossings (baseLabel S) j, D.pinnedFactor k α z

theorem StableAt.splitWeight_one (hs : D.StableAt (baseLabel S) j t)
    (ht : ∀ X, (t X).re = 0)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ)) :
    (∏ α ∈ (labeling S).crossings (baseLabel S) j, D.splitWeight k q t α) = 1 := by
  rw [hs.splitWeight_prod k q ht]
  exact Finset.prod_eq_one fun α hα => by rw [hq α hα, div_self (k α).ne_zero]

variable [MeasurableSpace G] [BorelSpace G] {cells : CompactLabel S → JacquetCell U}
  {ℓ : σ.Space →L[ℂ] ℂ}

/-- Geometric and analytic input for a minimal gallery of split walls. -/
structure SplitPresentation (D : RootSpectrum S) (q : Module.Dual ℝ S.splitPart → ℝ≥0)
    (B : RootBases S) (r : ℝ≥0) (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ℓ : σ.Space →L[ℂ] ℂ) : Prop where
  scale : r ≠ 0
  irreducible : σ.IsIrreducible
  unitary : σ.IsUnitary
  nonzero : ℓ ≠ 0
  minimal : S.IsMinimal
  cartan : B.CartanPaired
  axes : D.TraceAxes
  tests : D.WallTests B r σ
  walls : D.SplitWalls q B r σ cells χ ℓ.toLinearMap
  generic : ∀ i, ∃ F, GenericCell F i.pair (cells i) χ
  translations : ∀ i l, (labeling S).pos i = (labeling S).pos l →
    TranslatedCells i l (cells i) (cells l)

namespace SplitPresentation

variable (p : D.SplitPresentation q B r σ cells χ ℓ)

/-- The gallery gives a specific regular normalization of the original integral. -/
def family (p : D.SplitPresentation q B r σ cells χ ℓ) (k : Module.Dual ℝ S.splitPart → ℂˣ)
    (j : CompactLabel S) : j.lift.MeromorphicFamily σ 0 :=
  (D.pinnedSystemOfTests k B p.scale p.irreducible p.unitary p.cartan p.axes p.tests).atLabel j

set_option maxHeartbeats 800000 in
theorem byIntegral (k : Module.Dual ℝ S.splitPart → ℂˣ) (j : CompactLabel S) :
    (p.family k j).ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j) :=
  (D.pinnedSystemOfTests k B p.scale p.irreducible p.unitary p.cartan p.axes p.tests).byIntegral_atLabel j

include p

set_option maxHeartbeats 1000000 in
theorem comparison (h : CuspidalJacquetExistence.{u,v,d}) (ht : ∀ X, (t X).re = 0)
    (hs : D.StableAt (baseLabel S) j t)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ)) :
    j.lift.IntegralComparison σ t (B.labelMeasure r j) (D.pinnedProduct k j) 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  have he := p.walls.atLabel k h ht p.scale p.irreducible p.unitary p.nonzero p.minimal p.cartan
    p.axes p.tests p.generic p.translations j
  rw [hs.splitWeight_one ht hq] at he
  obtain ⟨hm, hf⟩ := B.labelMeasure_law p.scale j
  intro y M hM
  exact he.of_integral (p.byIntegral k j) hm p.unitary ht hM

variable {N : j.lift.MeromorphicFamily σ x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S σ z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act σ) z)}

theorem whittaker (h : CuspidalJacquetExistence.{u,v,d}) (ht : ∀ X, (t X).re = 0)
    (hs : D.StableAt (baseLabel S) j t)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ))
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    (e : EntireJacquet (cells (baseLabel S)) χ σ ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act σ) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation σ t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  ((p.comparison h ht hs hq hn).at_families e e').whittaker rfl

theorem exceptional (h : CuspidalJacquetExistence.{u,v,d}) (ht : ∀ X, (t X).re = 0)
    (hs : D.StableAt (baseLabel S) j t)
    (hq : ∀ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ) = (k α : ℂ))
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act σ) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act σ) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation σ t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  p.whittaker h ht hs hq hn ((p.translations _ _ he).left_entire he hε e) e'

end SplitPresentation
end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
