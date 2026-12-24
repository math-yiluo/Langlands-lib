import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelMeasure
import Langlands.Representation.RealReductive.UnitaryAdmissibility

/-! # Normalized comparisons induced from an irreducible unitary Levi coefficient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.GroupScheme.SplitExistence
  Langlands.HarmonicAnalysis _root_.MeasureTheory Set

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi}
  {σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup} {x : Q.ComplexDual} {y : P.ComplexDual}
  {U : Subgroup G} {χ : U →* ℂˣ}

namespace WeylLift

variable {w : WeylLift Q S}

theorem refinement_irreducible (hi : σ.IsIrreducible) :
    (P.refinementCoefficient Q σ).IsIrreducible := by
  refine ⟨hi.1, fun W hc hs => hi.2 W hc ?_⟩
  intro g v hv
  obtain ⟨m, rfl⟩ := (P.refinementZeroLeviEquiv Q).symm.surjective g
  exact hs m v hv

theorem refinement_unitary (hu : σ.IsUnitary) : (P.refinementCoefficient Q σ).IsUnitary :=
  fun g => hu ((P.refinementZeroLeviEquiv Q).symm g)

theorem admissible_ambient (w : WeylLift Q S) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) :
    Langlands.Archimedean.IsAdmissible (w.ambient.act (P.refinementCoefficient Q σ)).action
      (P.refinement S).zeroLevi.maximalCompact :=
  (P.refinement S).zeroLevi.isAdmissible_of_isIrreducible_isUnitary _
    (w.ambient.act_irreducible (refinement_irreducible hi))
    (w.ambient.act_unitary (refinement_unitary hu))

/-- Transport an inner comparison to the refined pair with the induced measure and multiplier. -/
theorem comparison_of_refinement [MeasurableSpace G] {a : JacquetCell U} [SFinite a.μ]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace w.ambient.domain] [BorelSpace w.ambient.domain]
    {μ : Measure w.domain} [IsFiniteMeasureOnCompacts μ] {c : Q.ComplexDual → ℂ}
    {A : w.MeromorphicFamily σ x}
    {N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)}
    {V : Subgroup P.zeroLeviSubgroup} {ψ : V →* ℂˣ}
    {L : Whittaker.functionals V ψ (Ind Q σ x)}
    {L' : Whittaker.functionals V ψ (Ind S (w.act σ) (w.parameter x))}
    {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)}
    {Ω' : ∀ z, Whittaker.functionals U χ (Ind (P.refinement S) (P.refinementCoefficient S (w.act σ)) z)}
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hμ : w.MeasureLaw μ) (hA : A.ByIntegral μ c)
    (hN : N.ByIntegral (w.ambientMeasure μ) (refinementMultiplier P Q c))
    {r : ℂ} (hJ : A.ComparisonAt x r L L') (h₁ : JacquetStages a χ σ x L.val Ω)
    (h₂ : JacquetStages a χ (w.act σ) (w.parameter x) L'.val Ω') :
    N.ComparisonAt (P.parabolicRefinementParameter Q x y) r
      (Ω (P.parabolicRefinementParameter Q x y))
      (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))) :=
  comparison_of_level_integrals hu hx hy (w.admissible_ambient hu hi) hμ
    w.hasOppositeRepresentatives (w.measurePreserving_quotientEquiv μ) hA hN
    isOpen_univ univ_nonempty (fun t _ => refinementMultiplier_apply c t.1 t.2) hJ h₁ h₂

end WeylLift

namespace SplitRadical

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier ArchimedeanFactors
  WeylLift

section Field

variable {T : ParabolicPair R} {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G}
  (p : SplitRadical ι T)

/-- The multiplier for a single pinned grade on the inner split coordinate. -/
def pinnedMultiplier (B : GradedFactor) (r : ℝ) (t : T.ComplexDual) : ℂ :=
  (B.inverseArthur (t (p.wallVector r)))⁻¹

theorem finite_quotientMeasure [MeasurableSpace F] [BorelSpace F]
    (μ : AdditiveHaarMeasure F) {w : WeylLift T T} [MeasurableSpace w.domain] [BorelSpace w.domain]
    (hw : ι sl2Weyl = w.rep) : IsFiniteMeasureOnCompacts (p.quotientMeasure μ w) := by
  let e := p.coord.trans (p.projection hw)
  have he : p.quotient w = ⇑e := funext fun x => (p.projection_coord hw x).symm
  rw [quotientMeasure, he]
  exact Measure.IsFiniteMeasureOnCompacts.map μ.measure e

end Field

variable [MeasurableSpace G] [BorelSpace G] {j : JacquetCell U} [SFinite j.μ]
  {w : WeylLift Q Q} [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.ambient.domain] [BorelSpace w.ambient.domain]
  {A : w.MeromorphicFamily σ x}
  {N : w.ambient.MeromorphicFamily (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q x y)}
  {ℓ : σ.Space →L[ℂ] ℂ}
  {Ω : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q σ) z)}
  {Ω' : ∀ z, Whittaker.functionals U χ (Ind (P.refinement Q) (P.refinementCoefficient Q (w.act σ)) z)}

/-- Comparison for an ambient Weyl lift induced by a real split step in the zero Levi. -/
theorem real_level_comparison {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b}) (hQ : Q.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hA : A.ByIntegral (p.quotientMeasure (realScaledMeasure c hc) w)
      (p.pinnedMultiplier ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1))
    (hN : N.ByIntegral (w.ambientMeasure (p.quotientMeasure (realScaledMeasure c hc) w))
      (refinementMultiplier P Q (p.pinnedMultiplier ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 1)))
    {L L'} (he : EntireJacquet (p.cell (realScaledMeasure c hc)) (p.character (realScaledCharacter a))
      σ ℓ.toLinearMap L)
    (he' : EntireJacquet (p.cell (realScaledMeasure c hc)) (p.character (realScaledCharacter a))
      (w.act σ) ℓ.toLinearMap L')
    (h₁ : JacquetStages j χ σ x (L x).val Ω)
    (h₂ : JacquetStages j χ (w.act σ) (w.parameter x) (L' (w.parameter x)).val Ω') :
    N.ComparisonAt (P.parabolicRefinementParameter Q x y)
      (((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt (x (p.wallVector 1)))
      (Ω (P.parabolicRefinementParameter Q x y))
      (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))) := by
  have := p.finite_quotientMeasure (realScaledMeasure c hc) hw
  exact comparison_of_refinement hu hi hx hy (p.law (realScaledMeasure c hc) hw) hA hN
    (p.real_comparison h hQ hw hu hi hℓ d hd b a c hc ha hx hA he he') h₁ h₂

/-- Comparison for an ambient Weyl lift induced by a complex split step in the zero Levi. -/
theorem complex_level_comparison {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (h : CuspidalJacquetExistence.{u,v,b}) (hQ : Q.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hx : ∀ X, (x X).re = 0) (hy : ∀ Y, (y Y).re = 0)
    (hA : A.ByIntegral (p.quotientMeasure (complexScaledMeasure c hc) w)
      (p.pinnedMultiplier ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2))
    (hN : N.ByIntegral (w.ambientMeasure (p.quotientMeasure (complexScaledMeasure c hc) w))
      (refinementMultiplier P Q (p.pinnedMultiplier ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 2)))
    {L L'} (he : EntireJacquet (p.cell (complexScaledMeasure c hc)) (p.character (complexScaledCharacter a))
      σ ℓ.toLinearMap L)
    (he' : EntireJacquet (p.cell (complexScaledMeasure c hc)) (p.character (complexScaledCharacter a))
      (w.act σ) ℓ.toLinearMap L')
    (h₁ : JacquetStages j χ σ x (L x).val Ω)
    (h₂ : JacquetStages j χ (w.act σ) (w.parameter x) (L' (w.parameter x)).val Ω') :
    N.ComparisonAt (P.parabolicRefinementParameter Q x y)
      (((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt (x (p.wallVector 2)))
      (Ω (P.parabolicRefinementParameter Q x y))
      (Ω' (w.ambient.parameter (P.parabolicRefinementParameter Q x y))) := by
  have := p.finite_quotientMeasure (complexScaledMeasure c hc) hw
  exact comparison_of_refinement hu hi hx hy (p.law (complexScaledMeasure c hc) hw) hA hN
    (p.complex_comparison h hQ hw hu hi hℓ d hd b a c hc ha hx hA he he') h₁ h₂

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
