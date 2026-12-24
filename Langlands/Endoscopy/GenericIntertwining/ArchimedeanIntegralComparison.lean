import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularComparison

/-! # Whittaker comparison from normalized Weyl integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
  Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory Set
open scoped Manifold

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {x ν : P.ComplexDual} {U : Subgroup G} {χ : U →* ℂˣ}

namespace WeylLift

variable {w : WeylLift P Q} [MeasurableSpace w.domain]

namespace MeromorphicFamily

/-- Regular on the imaginary axis and given meromorphically by multiplying the
continued Weyl integral for `μ` by `c`. -/
def ByIntegral (N : w.MeromorphicFamily σ x) (μ : Measure w.domain)
    (c : P.ComplexDual → ℂ) : Prop :=
  ∃ (D : Set P.ComplexDual) (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c D)
    (J : w.MeromorphicFamily σ x), J.FromIntegral μ ∧ N.NormalizedBy J hc

variable {N : w.MeromorphicFamily σ x} {μ : Measure w.domain} {c : P.ComplexDual → ℂ}

theorem ByIntegral.regular (h : N.ByIntegral μ c) : N.RegularOnImaginary := by
  obtain ⟨_, _, _, _, hn⟩ := h
  exact hn.regular

/-- The chosen regular domain for the multiplier can be changed. -/
theorem ByIntegral.normalizedBy (h : N.ByIntegral μ c) {D : Set P.ComplexDual}
    (hc : IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) c D) :
    ∃ J : w.MeromorphicFamily σ x, J.FromIntegral μ ∧ N.NormalizedBy J hc := by
  obtain ⟨_, hc', J, hj, hn⟩ := h
  have e : (J.scale hc').Agrees (J.scale hc) := fun _ _ _ _ => rfl
  exact ⟨J, hj, hn.regular, hn.agrees.trans e⟩

end MeromorphicFamily

theorem byIntegral_leftFamily (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x : P.ComplexDual) (μ : Measure w.domain) [IsProbabilityMeasure μ]
    (hσ : σ.IsUnitary) (hw : w.Carries) (hk : w.rep ∈ R.maximalCompact) :
    (w.leftFamily σ x hw hk).ByIntegral μ (fun _ => 1) :=
  ⟨univ, isMeromorphicOn_const 1, _, w.fromIntegral_leftFamily σ x μ hw hk,
    w.normalizedBy_leftFamily σ x hσ hw hk⟩

end WeylLift

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  {A : a.MeromorphicFamily σ x} {B : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  {N : w.MeromorphicFamily σ x}
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)
  [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
  [BorelSpace a.domain] [BorelSpace b.domain] [BorelSpace w.domain]
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ]
  [SFinite μ] [SFinite η]
  {c e : P.ComplexDual → ℂ} {d : Q.ComplexDual → ℂ} {W : Set P.ComplexDual}

include p had hbd in
/-- Derive the product comparison from the measures of the three Weyl integrals
and factorization of their normalizing multipliers on an open set. -/
theorem comparison_of_integrals (hσ : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hμ : a.MeasureLaw μ) (hη : b.MeasureLaw η) (hξ : w.MeasureLaw ξ)
    (ha : a.HasOppositeRepresentatives) (hb : b.HasOppositeRepresentatives)
    (hw : w.HasOppositeRepresentatives) (hn : a.NoCancellation b)
    (hp : MeasurePreserving p.chart (μ.prod η) ξ)
    (hA : A.ByIntegral μ c) (hB : B.ByIntegral η d) (hN : N.ByIntegral ξ e)
    (ho : IsOpen W) (hne : W.Nonempty) (hf : ∀ t ∈ W, e t = c t * d (a.parameter t))
    {r s : ℂ} {Ω : Whittaker.functionals U χ (Ind P σ ν)}
    {Ω₁ : Whittaker.functionals U χ (Ind Q (a.act σ) (a.parameter ν))}
    {Ω₂ : Whittaker.functionals U χ (Ind S (w.act σ) (w.parameter ν))}
    (qA : A.ComparisonAt ν r Ω Ω₁)
    (qB : B.ComparisonAt (a.parameter ν) s Ω₁ (Whittaker.functionalsComap (p.align σ ν) Ω₂)) :
    N.ComparisonAt ν (r * s) Ω Ω₂ := by
  obtain ⟨_, _, J, hJ, hAJ⟩ := hA
  obtain ⟨_, _, K, hK, hBK⟩ := hB
  obtain ⟨_, he, L, hL, hNL⟩ := hN
  have hj := p.normalizedBy_join had hbd hσ hμ hη hξ ha hb hw hn hp hJ hK hL he ho hne hf hAJ hBK
  exact p.comparison_of_agrees had hbd hσ qA qB (hNL.agrees.trans hj.agrees.symm)
    (hNL.regular.at_imaginary hν)

end Product

namespace SplitRadical

variable {w : WeylLift P P} [MeasurableSpace w.domain] {N : w.MeromorphicFamily σ x}

theorem normalizedIntegral_of_byIntegral {F : Type*} [RCLike F] [MeasurableSpace F]
    {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) (μ : AdditiveHaarMeasure F)
    {r : ℝ} (hr : 0 < r) {A : GradedFactor} (hν : ∀ X, (ν X).re = 0)
    (hN : N.ByIntegral (p.quotientMeasure μ w) (fun t => (A.inverseArthur (t (p.wallVector r)))⁻¹)) :
    p.NormalizedIntegral μ hr A (N.rebase ν) := by
  obtain ⟨J, hJ, hn⟩ := hN.normalizedBy
    (P.wallEval_meromorphic (pinned_meromorphic A) (p.wallVector_ne hr))
  exact p.normalizedIntegral_rebase μ hr hν hJ hn

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier ArchimedeanFactors

variable [MeasurableSpace G] [BorelSpace G] [BorelSpace w.domain] {ℓ : σ.Space →L[ℂ] ℂ}

/-- Comparison for a real split step in any compact picture. -/
theorem real_comparison {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hν : ∀ X, (ν X).re = 0)
    (hN : N.ByIntegral (p.quotientMeasure (realScaledMeasure c hc) w)
      (fun t => (((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc).inverseArthur
        (t (p.wallVector 1)))⁻¹)) {Ω Ω'}
    (he : EntireJacquet (p.cell (realScaledMeasure c hc)) (p.character (realScaledCharacter a))
      σ ℓ.toLinearMap Ω)
    (he' : EntireJacquet (p.cell (realScaledMeasure c hc)) (p.character (realScaledCharacter a))
      (w.act σ) ℓ.toLinearMap Ω') :
    N.ComparisonAt ν (((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt
      (ν (p.wallVector 1))) (Ω ν) (Ω' (w.parameter ν)) := by
  refine ⟨hN.regular.at_imaginary hν, ?_⟩
  have hn := p.normalizedIntegral_of_byIntegral (realScaledMeasure c hc)
    (by norm_num : (0 : ℝ) < 1) (A := ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc)) hν hN
  exact (p.real_imaginary h hP hw hu hi hℓ d hd b a c hc ha (hν p.H) hn).equation he he'

/-- Comparison for a complex split step in any compact picture. -/
theorem complex_comparison {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hν : ∀ X, (ν X).re = 0)
    (hN : N.ByIntegral (p.quotientMeasure (complexScaledMeasure c hc) w)
      (fun t => (((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc).inverseArthur
        (t (p.wallVector 2)))⁻¹)) {Ω Ω'}
    (he : EntireJacquet (p.cell (complexScaledMeasure c hc)) (p.character (complexScaledCharacter a))
      σ ℓ.toLinearMap Ω)
    (he' : EntireJacquet (p.cell (complexScaledMeasure c hc)) (p.character (complexScaledCharacter a))
      (w.act σ) ℓ.toLinearMap Ω') :
    N.ComparisonAt ν (((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc).ratioAt
      (ν (p.wallVector 2))) (Ω ν) (Ω' (w.parameter ν)) := by
  refine ⟨hN.regular.at_imaginary hν, ?_⟩
  have hn := p.normalizedIntegral_of_byIntegral (complexScaledMeasure c hc)
    (by norm_num : (0 : ℝ) < 2) (A := ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc)) hν hN
  exact (p.complex_imaginary h hP hw hu hi hℓ d hd b a c hc ha (hν p.H) hn).equation he he'

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
