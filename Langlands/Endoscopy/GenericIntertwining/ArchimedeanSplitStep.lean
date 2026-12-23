import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitRestriction

/-! # The smooth split step over the real and complex fields -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.HarmonicAnalysis Langlands.LocalFactor
  Langlands.LocalFactor.Archimedean
  MeasureTheory RootFourier

universe u v b

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F}

/-- The rank one calculation on the scalar upper triangular model. -/
def SplitFormula (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (m : ℕ) (η : Fˣ → ℂˣ) (s γ : ℂ) : Prop :=
  ∀ f, Split.UpperLaw m η s f → Continuous f → Split.ContinuedComparison ψ μ f γ

theorem SplitFormula.real (d : RealCharacterData) (a : ℝˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) ^ 2 = |(a : ℝ)|) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1) :
    SplitFormula (realScaledCharacter a) (realScaledMeasure c hc) 1 d.character s
      (d.gammaValue a c hc (RealRoot.point d s h₀ h₁)) :=
  fun _ => RealRoot.continuedComparison d a c hc h h₀ h₁

theorem SplitFormula.complex (d : ComplexCharacterData) (a : ℂˣ) (c : NNReal) (hc : 0 < c)
    (h : (c : ℝ) = ‖(a : ℂ)‖) {s : ℂ} (h₀ : 0 < (s + d.exponent).re)
    (h₁ : (s + d.exponent).re < 1 / 2) :
    SplitFormula (complexScaledCharacter a) (complexScaledMeasure c hc) 2 d.character s
      (d.gammaValue a c hc (ComplexRoot.point d s h₀ (by linarith))) :=
  fun _ => ComplexRoot.continuedComparison d a c hc h h₀ h₁

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  {m : ℕ} {η : Fˣ → ℂˣ} {s γ : ℂ}

/-- Jacquet cells and a continuation in the reflected induced representation for
one smooth split step. The line parameter is zero at the desired target. -/
structure SplitStep (ι : SL2.G F →ₜ* G) (w : WeylLift P Q) [MeasurableSpace w.domain]
    (ξ : Measure w.domain) (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (Λ : Module.Dual ℂ (P.normalizedInductionSmooth σ ν))
    (Λ' : Module.Dual ℂ (Q.normalizedInductionSmooth (w.act σ) (w.parameter ν))) where
  root : SplitRoot ι w μ ξ
  ℓ : σ.Space →L[ℂ] ℂ
  U : Subgroup G
  V : Subgroup G
  χ : U →* ℂˣ
  χ' : V →* ℂˣ
  a : JacquetCell U
  a' : JacquetCell V
  source : SplitCell ι ψ μ a χ
  target : SplitCell ι ψ μ a' χ'
  integral : ∀ f : P.normalizedInductionSmooth σ ν,
    Integrable (integrand a χ ℓ.toLinearMap f) a.μ ∧
    (∫ y, integrand a χ ℓ.toLinearMap f y ∂a.μ) = Λ f
  δ : Q.ComplexDual
  height : ∀ x, δ (Q.iwasawaHeight (ι (SL2.chart x))⁻¹) = (Split.height x : ℂ)
  Ω : ∀ z : ℂ, Whittaker.functionals V χ' (Ind Q (w.act σ) (w.parameter ν + z • δ))
  A : Set ℂ
  positive : ∃ z ∈ A, 0 < z.re
  continuation : Continues a' χ' (w.act σ) (fun z => w.parameter ν + z • δ)
    ℓ.toLinearMap Ω Set.univ A
  value : ∀ f, (Ω 0).val (flatTransport (w.act σ) (w.parameter ν)
    (w.parameter ν + (0 : ℂ) • δ) f) = Λ' f

theorem SplitStep.coefficient {ι : SL2.G F →ₜ* G} {w : WeylLift P Q} [MeasurableSpace w.domain]
    {ξ : Measure w.domain} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {Λ : Module.Dual ℂ (P.normalizedInductionSmooth σ ν)}
    {Λ' : Module.Dual ℂ (Q.normalizedInductionSmooth (w.act σ) (w.parameter ν))}
    {J : w.Operator σ ν} (h : SplitStep ι w ξ ψ μ σ ν Λ Λ') (hJ : w.Realizes ξ J)
    (hw : SplitWeight ι σ ν h.ℓ m η s) (hc : SplitFormula ψ μ m η s γ)
    (f : P.normalizedInductionSmooth σ ν) : γ * Λ' (J f) = Λ f := by
  have he := hc _ (hw.upperLaw f) (continuous_splitRead ι h.ℓ f)
  have ht := h.target.continuation h.continuation h.positive h.height (J f)
  rw [← h.root.intertwine hJ h.ℓ f] at ht
  rw [← h.value (J f)]
  obtain ⟨hi, hΛ⟩ := h.integral f
  exact (he.coefficient ht).trans ((h.source.pull f h.ℓ hi).2.trans hΛ)

namespace WeylLift

variable {S T : ParabolicPair P.zeroLevi} {U : Subgroup G} {c : JacquetCell U} [SFinite c.μ]
  {χ : U →* ℂˣ} {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
  {ν : S.ComplexDual} {κ : P.ComplexDual} {w : WeylLift S T}
  [MeasurableSpace w.domain] [MeasurableSpace w.ambient.domain]
  {ξ : Measure w.domain} {ζ : Measure w.ambient.domain}
  {J : w.Operator σ ν} {L : w.ambient.Operator (P.refinementCoefficient S σ)
    (P.parabolicRefinementParameter S ν κ)}
  {Ω : Whittaker.functionals U χ (Ind (P.refinement S) (P.refinementCoefficient S σ)
    (P.parabolicRefinementParameter S ν κ))}
  {Ω' : Whittaker.functionals U χ (Ind (P.refinement T) (w.ambient.act (P.refinementCoefficient S σ))
    (w.ambient.parameter (P.parabolicRefinementParameter S ν κ)))}
  {Λ : Module.Dual ℂ (S.normalizedInductionSmooth σ ν)}
  {Λ' : Module.Dual ℂ (T.normalizedInductionSmooth (w.act σ) (w.parameter ν))}

/-- A single letter of the ambient reduction from a split root in the Levi. -/
theorem reduction_of_split (hm : MeasurePreserving w.quotientEquiv ξ ζ)
    (hJ : w.Realizes ξ J) (hL : w.ambient.Realizes ζ L)
    (h : HeredityData c χ σ ν κ Λ Ω.val)
    (h' : HeredityData c χ (w.act σ) (w.parameter ν) κ Λ'
      (fun f => Ω'.val ⟨f.val, by rw [w.ambient_parameter ν κ]; exact f.property⟩))
    {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (r : SplitStep ι w ξ ψ μ σ ν Λ Λ')
    (hw : SplitWeight ι σ ν r.ℓ m η s) (hc : SplitFormula ψ μ m η s γ)
    {I : Type*} {C : I → ℂ} (i : I) (hi : C i = γ) :
    Reduction χ C w.ambient (P.refinementCoefficient S σ)
      (P.parabolicRefinementParameter S ν κ) L Ω Ω' [i] := by
  refine reduction_of_heredity hm hJ hL h h' i ?_
  rw [hi]
  exact r.coefficient hJ hw hc

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
