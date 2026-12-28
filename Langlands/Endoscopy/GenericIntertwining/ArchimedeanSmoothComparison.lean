import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralMatching
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPinnedProduct

/-! # Smooth normalizations of the split Weyl integral -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Langlands.Analysis.Meromorphic _root_.MeasureTheory Module Set
open scoped NNReal Manifold

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum

open WeylLift WeylLift.CompactLabel Component

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {D : RootSpectrum S} {j : CompactLabel S}
  {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} (τ : D.RealTrace a c hc j)

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

include τ in
theorem RealTrace.ground_eq_entire_mul : D.groundProduct a c hc j =
    (fun z => ((D.pinnedEntire 1 (baseLabel S) j).val z : ℂ) *
      D.multiplier.scalar (baseLabel S) j z) := by
  rw [τ.groundProduct_eq, D.pinnedEntire_mul]
  exact funext fun z => (directionMultiplier_apply (D.pinnedFactor 1) (baseLabel S) j z).symm

include τ in
theorem RealTrace.groundMero : IsMeromorphicOn 𝓘(ℂ, S.ComplexDual) (D.groundProduct a c hc j)
    (D.multiplier.domain (baseLabel S) j) := by
  rw [τ.ground_eq_entire_mul]
  have hm := (D.pinnedEntire 1 (baseLabel S) j).mero.mul (D.multiplier.mero (baseLabel S) j)
  rw [univ_inter] at hm
  exact hm

/-- The prescribed measure and scalar, with no choice of wall bases in the data. -/
def RealTrace.splitData (τ : D.RealTrace a c hc j) : j.lift.IntegralData where
  measure := D.splitMeasure j
  finite := (D.splitMeasure_spec j).2.2
  law := (D.splitMeasure_spec j).1
  scalar := D.groundProduct a c hc j
  domain := D.multiplier.domain (baseLabel S) j
  mero := τ.groundMero

namespace SplitPresentation

private theorem smooth_of_roots {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
    (B : RootBases S) {r : ℝ≥0} (hs : r ≠ 0) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hp : B.CartanPaired) (ht : D.TraceAxes) (tests : D.WallTests B r σ)
    (j : CompactLabel S) (k : ℂ) {I : j.lift.IntegralData}
    (hm : I.Matches (B.rootVolume r j.lift j.lift)
      (fun z => k * (((D.pinnedEntire 1 (baseLabel S) j).val z : ℂ) *
        D.multiplier.scalar (baseLabel S) j z))) :
    ∃ N : j.lift.MeromorphicFamily σ 0, I.Normalizes N := by
  obtain ⟨M, hM⟩ := D.exists_smooth hs hi hu B hp ht tests
  have h₀ := hM.atCompactLift j.lift j.compact
  have h₁ := h₀.multiply (w := j.lift) (D.pinnedEntire 1 (baseLabel S) j).mero
  have hf := h₁.multiply (w := j.lift) (isMeromorphicOn_const k)
  exact ⟨_, hm.normalizes hf⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {cells : CompactLabel S → JacquetCell U} {π : HilbertRepresentation.{v,b} S.leviSubgroup}
  {ℓ : π.Space →L[ℂ] ℂ} (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  {I : j.lift.IntegralData} (hm : I.Matches (D.splitMeasure j) (D.groundProduct a c hc j))

include p τ

include hm in
set_option maxHeartbeats 1200000 in
theorem exists_matching : ∃ N : j.lift.MeromorphicFamily (onZero π) 0, I.Normalizes N := by
  have he := (p.walls.matches_roots p.scale).mp hm
  rw [τ.ground_eq_entire_mul] at he
  exact smooth_of_roots B p.scale p.irreducible p.unitary p.cartan p.axes p.tests j _ he

theorem exists_smooth_split : ∃ N : j.lift.MeromorphicFamily (onZero π) 0,
    N.SmoothIntegral (D.splitMeasure j) τ.groundMero :=
  p.exists_matching τ (I := τ.splitData) τ.splitData.matches_self

variable [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {t x : S.ComplexDual}
  {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}
  (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ) (hr : LeviSymmetry π ℓ j)

include h d hr

include hm in
theorem matchingComparison :
    j.lift.IntegralComparison (onZero π) t I.measure I.scalar 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  have := I.finite
  have hv := p.unitGroundComparison τ h d hr (p.unitGroundIntegral τ)
  intro y M hM
  exact hv.of_integral (hm.byIntegral (p.splitIntegral τ)) I.law p.unitary d.imaginary hM

theorem exists_smooth_comparison : ∃ N : j.lift.MeromorphicFamily (onZero π) 0,
    N.SmoothIntegral (D.splitMeasure j) τ.groundMero ∧
    N.JacquetComparison t 1 (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  obtain ⟨M,hM⟩ := p.exists_smooth_split τ
  have hs : τ.splitData.Normalizes M := hM
  exact ⟨M, hM, p.matchingComparison τ τ.splitData.matches_self h d hr
    (IntegralData.byIntegral hs)⟩

include hm

theorem matchingWhittaker (hn : I.Normalizes N)
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) :=
  ((p.matchingComparison τ hm h d hr (IntegralData.byIntegral hn)).at_families e e').whittaker rfl

theorem matchingExceptional (hn : I.Normalizes N)
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) :=
  p.matchingWhittaker τ hm h d hr hn ((p.translations _ _ he).left_entire he hε e) e'

end SplitPresentation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootSpectrum
