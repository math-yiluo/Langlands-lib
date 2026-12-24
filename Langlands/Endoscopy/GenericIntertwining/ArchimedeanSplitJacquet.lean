import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGeneric
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitGrade

/-! # Cuspidal Jacquet continuation in the split chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean MeasureTheory RootFourier
  ArchimedeanFactors

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {w : WeylLift P P} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ℓ : σ.Space →L[ℂ] ℂ}

section Field

variable {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F] {ι : SL2.G F →ₜ* G}
  (p : SplitRadical ι P) (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)

omit [MeasurableSpace G] [BorelSpace G] in
/-- A Weyl translate of the zero Levi meets the upper radical trivially. -/
theorem trivial_intersection (w : WeylLift P P) (m : P.zeroLeviSubgroup)
    (n : P.nilradicalSubgroup) (h : (n : G) = w.rep * (m : G) * w.rep⁻¹) :
    m = 1 ∧ n = 1 := by
  have he : (w.levi.symm m : G) = n := by
    have hc := w.conjM (w.levi.symm m)
    rw [w.levi.apply_symm_apply] at hc
    rw [h, hc]
    simp [mul_assoc]
  have hL : (n : G) ∈ P.leviSubgroup := by
    rw [← he]
    exact (w.levi.symm m).property.1
  let s : P.inducingSubgroup := ⟨n, P.leviSubgroup_le_inducingSubgroup hL⟩
  have hn : (n : G) = 1 :=
    (P.inducingLevi_eq (s := s) hL P.nilradicalSubgroup.one_mem (mul_one _)).symm.trans
      (P.inducingLevi_eq (s := s) P.leviSubgroup.one_mem n.property (one_mul _))
  refine ⟨w.levi.symm.injective ?_, Subtype.ext hn⟩
  rw [map_one]
  exact Subtype.ext (he.trans hn)

/-- Continuity on the Hilbert space gives a bound with just the empty derivative word. -/
theorem smoothWhittaker (hw : ι sl2Weyl = w.rep)
    (hℓ : ∃ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ℓ v ≠ 0) :
    SmoothWhittaker (p.cell μ) (p.character ψ) σ ℓ.toLinearMap where
  continuous := by
    refine ⟨(normSeminorm ℂ ℂ).comp ℓ.toLinearMap, ℓ.continuous.norm, {[]}, 1, ?_⟩
    intro v
    simp only [Finset.sum_singleton, iteratedLieDerivativeFrechet_nil, one_mul]
    exact le_rfl
  nonzero := hℓ
  equivariant m n hn v _ := by
    change (n : G) = ι sl2Weyl * (m : G) * (ι sl2Weyl)⁻¹ at hn
    rw [hw] at hn
    obtain ⟨rfl, rfl⟩ := trivial_intersection w m n hn
    simp
    rfl

/-- Existence of a continuation on the canonical split cell which is nonzero
at every parameter. -/
def HasJacquet (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ℓ : σ.Space →L[ℂ] ℂ) : Prop :=
  ∃ Ω, EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω ∧ ∀ x, Ω x ≠ 0

/-- Apply cuspidal continuation to the canonical cell and the prescribed functional. -/
theorem exists_family (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hc : P.IsCuspidal) (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hℓ : ∃ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ℓ v ≠ 0) :
    p.HasJacquet ψ μ σ ℓ :=
  h P.oppositePair P _ _ σ _ (p.genericCell ψ μ hP hw) hc hu hd
    (p.smoothWhittaker ψ μ hw hℓ)

end Field

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

/-- Two nonvanishing continuations satisfying the real coefficient identity
throughout the strip with the same inducing functional. -/
theorem real_families {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal) (hcusp : P.IsCuspidal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary)
    (hσ : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hσ' : P.zeroLevi.IsIrreducibleDiscreteSeries (w.act σ))
    (hℓ : ∃ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ℓ v ≠ 0)
    (hℓ' : ∃ v ∈ smoothVectorsFrechet P.zeroLevi (w.act σ).toFrechet, ℓ v ≠ 0)
    (d : RealCharacterData) (hd : d.exponent.re = 0) (hcpt : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|) :
    ∃ Ω Ω', EntireJacquet (p.cell (realScaledMeasure c hc))
      (p.character (realScaledCharacter a)) σ ℓ.toLinearMap Ω ∧
      EntireJacquet (p.cell (realScaledMeasure c hc))
        (p.character (realScaledCharacter a)) (w.act σ) ℓ.toLinearMap Ω' ∧
      (∀ x, Ω x ≠ 0) ∧ (∀ x, Ω' x ≠ 0) ∧
      ∀ (ν : P.ComplexDual) (h₀ : 0 < (ν p.H).re), (ν p.H).re < 1 →
        ∀ f : P.normalizedInductionSmooth σ ν,
          ((RealBlocks.singleCharacter d hd).grade a c hc).gamma (ν p.H - d.exponent) *
            (Ω' (w.parameter ν)).val (p.standardOperator (realScaledMeasure c hc) hw h₀ hu f) =
            (Ω ν).val f := by
  obtain ⟨Ω, he, hn⟩ := p.exists_family (realScaledCharacter a) (realScaledMeasure c hc)
    h hP hcusp hw hu hσ hℓ
  obtain ⟨Ω', he', hn'⟩ := p.exists_family (realScaledCharacter a) (realScaledMeasure c hc)
    h hP hcusp hw (fun g => hu (w.levi g)) hσ' hℓ'
  exact ⟨Ω, Ω', he, he', hn, hn', fun _ => p.real_coefficient hw hu d hd hcpt a c hc ha he he'⟩

/-- The corresponding complex identity uses half the coroot parameter. -/
theorem complex_families {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal) (hcusp : P.IsCuspidal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary)
    (hσ : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hσ' : P.zeroLevi.IsIrreducibleDiscreteSeries (w.act σ))
    (hℓ : ∃ v ∈ smoothVectorsFrechet P.zeroLevi σ.toFrechet, ℓ v ≠ 0)
    (hℓ' : ∃ v ∈ smoothVectorsFrechet P.zeroLevi (w.act σ).toFrechet, ℓ v ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent.re = 0) (hcpt : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖) :
    ∃ Ω Ω', EntireJacquet (p.cell (complexScaledMeasure c hc))
      (p.character (complexScaledCharacter a)) σ ℓ.toLinearMap Ω ∧
      EntireJacquet (p.cell (complexScaledMeasure c hc))
        (p.character (complexScaledCharacter a)) (w.act σ) ℓ.toLinearMap Ω' ∧
      (∀ x, Ω x ≠ 0) ∧ (∀ x, Ω' x ≠ 0) ∧
      ∀ (ν : P.ComplexDual) (h₀ : 0 < (ν p.H).re), (ν p.H).re < 1 →
        ∀ f : P.normalizedInductionSmooth σ ν,
          ((ComplexBlocks.singleCharacter d hd).grade a c hc).gamma (ν p.H / 2 - d.exponent) *
            (Ω' (w.parameter ν)).val (p.standardOperator (complexScaledMeasure c hc) hw h₀ hu f) =
            (Ω ν).val f := by
  obtain ⟨Ω, he, hn⟩ := p.exists_family (complexScaledCharacter a) (complexScaledMeasure c hc)
    h hP hcusp hw hu hσ hℓ
  obtain ⟨Ω', he', hn'⟩ := p.exists_family (complexScaledCharacter a) (complexScaledMeasure c hc)
    h hP hcusp hw (fun g => hu (w.levi g)) hσ' hℓ'
  exact ⟨Ω, Ω', he, he', hn, hn', fun _ => p.complex_coefficient hw hu d hd hcpt a c hc ha he he'⟩

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
