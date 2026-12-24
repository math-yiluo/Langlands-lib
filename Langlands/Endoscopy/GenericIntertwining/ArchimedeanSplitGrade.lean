import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOpposition
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGrades

/-! # The smooth split coefficient as a tempered grade -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean MeasureTheory RootFourier

namespace ArchimedeanFactors

/-- The real grade of a single unitary character. -/
def RealBlocks.singleCharacter (d : RealCharacterData) (hd : d.exponent.re = 0) : RealBlocks :=
  ⟨[.character d], by simpa [exponent] using hd⟩

/-- The complex grade of a single unitary character. -/
def ComplexBlocks.singleCharacter (d : ComplexCharacterData) (hd : d.exponent.re = 0) :
    ComplexBlocks := ⟨[d], by simpa using hd⟩

theorem RealBlocks.gamma_singleCharacter (d : RealCharacterData) (hd : d.exponent.re = 0)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (s : d.GammaRegularPoint) :
    ((singleCharacter d hd).grade a c hc).gamma s.val = (d.gammaValue a c hc s : ℂ) := by
  rw [d.coe_gammaValue, ← mul_div_assoc]
  change (realEpsilon [.character d] a c hc s.val : ℂ) *
    (realLFactor [.character d]).denominator s.val /
    (realLFactor [.character d.inverse]).denominator (1 - s.val) = _
  rw [realEpsilon_singleton, realLFactor_singleton, realLFactor_singleton]
  rfl

theorem ComplexBlocks.gamma_singleCharacter (d : ComplexCharacterData) (hd : d.exponent.re = 0)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (s : d.GammaRegularPoint) :
    ((singleCharacter d hd).grade a c hc).gamma s.val = (d.gammaValue a c hc s : ℂ) := by
  rw [d.coe_gammaValue, ← mul_div_assoc]
  change (complexEpsilon [d] a c hc s.val : ℂ) * (complexLFactor [d]).denominator s.val /
    (complexLFactor [d.inverse]).denominator (1 - s.val) = _
  rw [complexEpsilon_singleton, complexLFactor_singleton, complexLFactor_singleton]

end ArchimedeanFactors

namespace SmoothModel.SplitRadical

open ArchimedeanFactors

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {w : WeylLift P P} [MeasurableSpace w.domain] [BorelSpace w.domain]
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {ℓ : σ.Space →L[ℂ] ℂ}

/-- The real grade acts at `ν(H) - v`, where `v` is the radial character exponent. -/
theorem real_coefficient {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (hw : ι sl2Weyl = w.rep) (hσ : σ.IsUnitary)
    (d : RealCharacterData) (hd : d.exponent.re = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    {Ω : ∀ x, Whittaker.functionals P.nilradicalSubgroup
      (p.character (realScaledCharacter a)) (Ind P σ x)}
    {Ω' : ∀ x, Whittaker.functionals P.nilradicalSubgroup
      (p.character (realScaledCharacter a)) (Ind P (w.act σ) x)}
    (h : EntireJacquet (p.cell (realScaledMeasure c hc))
      (p.character (realScaledCharacter a)) σ ℓ.toLinearMap Ω)
    (h' : EntireJacquet (p.cell (realScaledMeasure c hc))
      (p.character (realScaledCharacter a)) (w.act σ) ℓ.toLinearMap Ω')
    (h₀ : 0 < (ν p.H).re) (h₁ : (ν p.H).re < 1) (f : P.normalizedInductionSmooth σ ν) :
    ((RealBlocks.singleCharacter d hd).grade a c hc).gamma (ν p.H - d.exponent) *
      (Ω' (w.parameter ν)).val (p.standardOperator (realScaledMeasure c hc) hw h₀ hσ f) =
      (Ω ν).val f := by
  let s := ν p.H - d.exponent
  have he : s + d.exponent = ν p.H := sub_add_cancel _ _
  have h₀' : 0 < (s + d.exponent).re := he.symm ▸ h₀
  have h₁' : (s + d.exponent).re < 1 := he.symm ▸ h₁
  have hg := RealBlocks.gamma_singleCharacter d hd a c hc (RealRoot.point d s h₀' h₁')
  change ((RealBlocks.singleCharacter d hd).grade a c hc).gamma (ν p.H - d.exponent) = _ at hg
  rw [hg]
  exact p.operator_coefficient hw h₀ hσ (p.law _ hw) h h' b (SplitRadial.real d)
    (by simp) (by rw [he, Nat.cast_one, one_mul]) (SplitFormula.real d a c hc ha h₀' h₁') f

/-- The trace character on the complex field gives the grade at `ν(H)/2 - v`. -/
theorem complex_coefficient {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (hw : ι sl2Weyl = w.rep) (hσ : σ.IsUnitary)
    (d : ComplexCharacterData) (hd : d.exponent.re = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    {Ω : ∀ x, Whittaker.functionals P.nilradicalSubgroup
      (p.character (complexScaledCharacter a)) (Ind P σ x)}
    {Ω' : ∀ x, Whittaker.functionals P.nilradicalSubgroup
      (p.character (complexScaledCharacter a)) (Ind P (w.act σ) x)}
    (h : EntireJacquet (p.cell (complexScaledMeasure c hc))
      (p.character (complexScaledCharacter a)) σ ℓ.toLinearMap Ω)
    (h' : EntireJacquet (p.cell (complexScaledMeasure c hc))
      (p.character (complexScaledCharacter a)) (w.act σ) ℓ.toLinearMap Ω')
    (h₀ : 0 < (ν p.H).re) (h₁ : (ν p.H).re < 1) (f : P.normalizedInductionSmooth σ ν) :
    ((ComplexBlocks.singleCharacter d hd).grade a c hc).gamma (ν p.H / 2 - d.exponent) *
      (Ω' (w.parameter ν)).val (p.standardOperator (complexScaledMeasure c hc) hw h₀ hσ f) =
      (Ω ν).val f := by
  let s := ν p.H / 2 - d.exponent
  have he : s + d.exponent = ν p.H / 2 := sub_add_cancel _ _
  have h₀' : 0 < (s + d.exponent).re := by rw [he, Complex.div_ofNat_re]; positivity
  have h₁' : (s + d.exponent).re < 1 / 2 := by rw [he, Complex.div_ofNat_re]; linarith
  have hg := ComplexBlocks.gamma_singleCharacter d hd a c hc
    (ComplexRoot.point d s h₀' (by linarith))
  change ((ComplexBlocks.singleCharacter d hd).grade a c hc).gamma
    (ν p.H / 2 - d.exponent) = _ at hg
  rw [hg]
  exact p.operator_coefficient hw h₀ hσ (p.law _ hw) h h' b (SplitRadial.complex d)
    Complex.finrank_real_complex (by rw [he, Nat.cast_ofNat]; ring)
    (SplitFormula.complex d a c hc ha h₀' h₁') f

end SmoothModel.SplitRadical
end Langlands.Endoscopy.GenericIntertwining
