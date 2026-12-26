import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalCells
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelReduction

/-! # Regular comparisons on minimal refinements with product Jacquet measures -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.GroupScheme.SplitExistence
  Langlands.HarmonicAnalysis _root_.MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

namespace WeylLift.MeromorphicFamily

variable {T : ParabolicPair R} {w : WeylLift P T}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {x ν : P.ComplexDual}

/-- A regular comparison realized on everywhere nonzero entire Jacquet families
for the indicated cells, character and common inducing form. -/
def JacquetComparison (N : w.MeromorphicFamily σ x) (ν : P.ComplexDual) (r : ℂ)
    (c d : JacquetCell U) (χ : U →* ℂˣ) (ω : Module.Dual ℂ σ.Space) : Prop :=
  ∃ Ω Ω', (EntireJacquet c χ σ ω Ω ∧ ∀ t, Ω t ≠ 0) ∧
    (EntireJacquet d χ (w.act σ) ω Ω' ∧ ∀ t, Ω' t ≠ 0) ∧
    N.ComparisonAt ν r (Ω ν) (Ω' (w.parameter ν))

variable {N : w.MeromorphicFamily σ x} {r : ℂ} {c d : JacquetCell U}
  {ω : Module.Dual ℂ σ.Space}

theorem JacquetComparison.at_families (h : N.JacquetComparison ν r c d χ ω) {Ω Ω'}
    (he : EntireJacquet c χ σ ω Ω) (he' : EntireJacquet d χ (w.act σ) ω Ω') :
    N.ComparisonAt ν r (Ω ν) (Ω' (w.parameter ν)) := by
  obtain ⟨_, _, ⟨h₁, _⟩, ⟨h₂, _⟩, e⟩ := h
  rwa [he.unique h₁, he'.unique h₂]

end WeylLift.MeromorphicFamily

variable {Q S : ParabolicPair P.zeroLevi} [BorelSpace G]
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}
  {ℓ : σ.Space →L[ℂ] ℂ} {j d d' : JacquetCell U}

namespace WeylLift

variable {w : WeylLift Q S} [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.ambient.domain] [BorelSpace w.ambient.domain]
  {A : w.MeromorphicFamily σ x}
  {N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)}
  {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ} {a a' : JacquetCell V}

set_option maxHeartbeats 1000000 in
/-- Lift a comparison of the inner entire families to the product-normalized cells
of two minimal refinements, using the outer cell on both sides. -/
theorem jacquetComparison_of_minimal (s : MinimalCells Q a j d ψ χ) (t : MinimalCells S a' j d' ψ χ)
    (h : CuspidalJacquetExistence.{u,v,b}) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    {μ : Measure w.domain} [IsFiniteMeasureOnCompacts μ] {c : Q.ComplexDual → ℂ}
    (hμ : w.MeasureLaw μ) (hA : A.ByIntegral μ c)
    (hN : N.ByIntegral (w.ambientMeasure μ) (refinementMultiplier P Q c))
    {r : ℂ} (hJ : ∀ {L L'}, EntireJacquet a ψ σ ℓ.toLinearMap L →
      EntireJacquet a' ψ (w.act σ) ℓ.toLinearMap L' →
      A.ComparisonAt x r (L x) (L' (w.parameter x))) :
    N.JacquetComparison (P.parabolicRefinementParameter Q x y) r s.fullCell t.fullCell χ ℓ.toLinearMap := by
  have := sFinite_of_opposite s.outer.choose_spec.opposite
  obtain ⟨L, Ω, ⟨hL, _⟩, hΩ, h₁⟩ := s.families (σ := σ) h hu hi hℓ
  obtain ⟨L', Ω', ⟨hL', _⟩, hΩ', h₂⟩ := t.families (σ := w.act σ) h (w.act_unitary hu)
    (w.act_irreducible hi) hℓ
  exact ⟨Ω, Ω', hΩ, hΩ', comparison_of_refinement hu hi hx hy hμ hA hN (hJ hL hL')
    (h₁ x).some (h₂ (w.parameter x)).some⟩

end WeylLift

namespace SplitRadical

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier ArchimedeanFactors WeylLift

variable {w : WeylLift Q Q} [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.ambient.domain] [BorelSpace w.ambient.domain]
  {A : w.MeromorphicFamily σ x}
  {N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)}

set_option maxHeartbeats 1000000 in
/-- A real split step with its product-normalized full Jacquet families. -/
theorem real_minimal_comparison {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b})
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hA : A.ByIntegral (p.quotientMeasure (realScaledMeasure c hc) w)
      (p.pinnedMultiplier ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1))
    (hN : N.ByIntegral (w.ambientMeasure (p.quotientMeasure (realScaledMeasure c hc) w))
      (refinementMultiplier P Q (p.pinnedMultiplier ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1)))
    (s : MinimalCells Q (p.cell (realScaledMeasure c hc)) j d' (p.character (realScaledCharacter a)) χ) :
    N.JacquetComparison (P.parabolicRefinementParameter Q x y)
      (((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt (x (p.wallVector 1)))
      s.fullCell s.fullCell χ ℓ.toLinearMap := by
  have := p.finite_quotientMeasure (realScaledMeasure c hc) hw
  refine jacquetComparison_of_minimal s s h hu hi hℓ hx hy (p.law (realScaledMeasure c hc) hw)
    hA hN ?_
  intro L L' he he'
  exact p.real_comparison h s.minimal hw hu hi hℓ d hd b a c hc ha hx hA he he'

set_option maxHeartbeats 1000000 in
/-- A complex split step with its product-normalized full Jacquet families. -/
theorem complex_minimal_comparison {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b})
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hA : A.ByIntegral (p.quotientMeasure (complexScaledMeasure c hc) w)
      (p.pinnedMultiplier ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2))
    (hN : N.ByIntegral (w.ambientMeasure (p.quotientMeasure (complexScaledMeasure c hc) w))
      (refinementMultiplier P Q (p.pinnedMultiplier ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2)))
    (s : MinimalCells Q (p.cell (complexScaledMeasure c hc)) j d' (p.character (complexScaledCharacter a)) χ) :
    N.JacquetComparison (P.parabolicRefinementParameter Q x y)
      (((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt (x (p.wallVector 2)))
      s.fullCell s.fullCell χ ℓ.toLinearMap := by
  have := p.finite_quotientMeasure (complexScaledMeasure c hc) hw
  refine jacquetComparison_of_minimal s s h hu hi hℓ hx hy (p.law (complexScaledMeasure c hc) hw)
    hA hN ?_
  intro L L' he he'
  exact p.complex_comparison h s.minimal hw hu hi hℓ d hd b a c hc ha hx hA he he'

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
