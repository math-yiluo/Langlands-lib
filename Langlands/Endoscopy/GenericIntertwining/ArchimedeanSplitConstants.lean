import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviSymmetry

/-! # The constant in a split gallery and the exact Whittaker criterion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Module WeylLift WeylLift.CompactLabel Component _root_.MeasureTheory
open scoped NNReal

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  [MeasurableSpace G] {S T : ParabolicPair R} {U : Subgroup G} {χ : U →* ℂˣ} {x t : S.ComplexDual}

/-- Entire Jacquet families in a comparison are nonzero. Evaluating at a section
where the source does not vanish detects the residual constant. -/
theorem WeylLift.MeromorphicFamily.JacquetComparison.whittaker_iff
    {w : WeylLift S T} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
    {N : w.MeromorphicFamily σ x} {c : ℂ} {a d : JacquetCell U} {ω : Dual ℂ σ.Space}
    (h : N.JacquetComparison t c a d χ ω) {Ω Ω'}
    (e : EntireJacquet a χ σ ω Ω) (e' : EntireJacquet d χ (w.act σ) ω Ω') :
    w.WhittakerEquation σ t (N.op t) (Ω t) (Ω' (w.parameter t)) ↔ c = 1 := by
  have hc := h.at_families e e'
  refine ⟨fun he => ?_, hc.whittaker⟩
  obtain ⟨Ψ, _, ⟨hΨ, hne⟩, _⟩ := h
  have hΩ : Ω t ≠ 0 := by rw [e.unique hΨ]; exact hne t
  by_contra hn
  apply hΩ
  apply Subtype.ext
  apply LinearMap.ext
  intro F
  have hm := hc.eval F
  have hf := DFunLike.congr_fun he F
  rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply] at hf
  rw [hf] at hm
  change (Ω t).val F = 0
  by_contra hF
  exact hn ((mul_eq_right₀ hF).mp hm)

namespace RootSpectrum.SplitPresentation

/-- Product of the relative measure scales on the walls separating the labels. -/
def scaleProduct (q : Dual ℝ S.splitPart → ℝ≥0) (j : CompactLabel S) : ℂ :=
  ∏ α ∈ (labeling S).crossings (baseLabel S) j, ((q α : ℝ) : ℂ)

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

variable [BorelSpace G]
  {π : HilbertRepresentation.{v,b} S.leviSubgroup} {ℓ : π.Space →L[ℂ] ℂ}
  {j : CompactLabel S} {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0}
  {B : RootBases S} {r : ℝ≥0} {cells : CompactLabel S → JacquetCell U}
  (p : D.SplitPresentation q B r (onZero π) cells χ ℓ)
  [MeasurableSpace S.zeroLevi.zeroGroup] [BorelSpace S.zeroLevi.zeroGroup]
  {μ : Measure S.zeroLevi.zeroGroup} {k : Dual ℝ S.splitPart → ℂˣ}
  {N : j.lift.MeromorphicFamily (onZero π) x}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind S (onZero π) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act (onZero π)) z)}

include p

set_option maxHeartbeats 1000000 in
theorem comparison_constants (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j) (k : Dual ℝ S.splitPart → ℂˣ) :
    j.lift.IntegralComparison (onZero π) t (B.labelMeasure r j) (D.pinnedProduct k j)
      (scaleProduct q j /
        ∏ α ∈ (labeling S).crossings (baseLabel S) j, (k α : ℂ))
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap := by
  have he := p.walls.atLabel k h d.imaginary p.scale p.irreducible p.unitary p.nonzero p.minimal
    p.cartan p.axes p.tests p.generic p.translations j
  rw [(p.stable_of_symmetry d.scalar hr).splitWeight_prod k q d.imaginary,
    Finset.prod_div_distrib] at he
  obtain ⟨hm, _⟩ := B.labelMeasure_law p.scale j
  intro y M hM
  exact he.of_integral (p.byIntegral k j) hm p.unitary d.imaginary hM

theorem whittaker_iff_constants (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j)
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    (e : EntireJacquet (cells (baseLabel S)) χ (onZero π) ℓ.toLinearMap Ω)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.WhittakerEquation (onZero π) t (N.op t) (Ω t) (Ω' (j.lift.parameter t)) ↔
      scaleProduct q j =
        ∏ α ∈ (labeling S).crossings (baseLabel S) j, (k α : ℂ) := by
  rw [(p.comparison_constants h d hr k hn).whittaker_iff e e']
  exact div_eq_one_iff_eq (Finset.prod_ne_zero_iff.mpr fun α _ => (k α).ne_zero)

theorem exceptional_iff_constants (h : CuspidalJacquetExistence.{u,v,b}) (d : InducingDatum π t μ)
    (hr : LeviSymmetry π ℓ j)
    (hn : N.ByIntegral (B.labelMeasure r j) (D.pinnedProduct k j))
    {ε : CompactLabel S} (he : (labeling S).pos (baseLabel S) = (labeling S).pos ε)
    (hε : ε.lift.Carries) {L} (e : EntireJacquet (cells ε) χ (ε.lift.act (onZero π)) ℓ.toLinearMap L)
    (e' : EntireJacquet (cells j) χ (j.lift.act (onZero π)) ℓ.toLinearMap Ω') :
    j.lift.ExceptionalEquation (onZero π) t ε.lift hε (N.op t)
      (L (ε.lift.parameter t)) (Ω' (j.lift.parameter t)) ↔
      scaleProduct q j =
        ∏ α ∈ (labeling S).crossings (baseLabel S) j, (k α : ℂ) :=
  p.whittaker_iff_constants h d hr hn ((p.translations _ _ he).left_entire he hε e) e'

end RootSpectrum.SplitPresentation
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
