import Langlands.Representation.RealReductive.LefschetzTraceTransfer
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.Integrability
import Langlands.Representation.RealReductive.ComplexLefschetzScalarFunctionStatement

/-! # Adding common trace and orbital tests -/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Set Langlands.LinearLieGroup Langlands.Shimura
open Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula
open scoped TensorProduct _root_.Topology

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace
  RealReductiveGroup.maximalCompactMeasurableSpace RealReductiveGroup.maximalCompactBorelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe w w₂

variable {n : ℕ}
local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n

variable (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n))
    (L : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
    (μ : Measure (⊤ : Subgroup (ComplexGroup n))) (μG : Measure (ComplexGroup n)) (W : Set (ComplexGroup n))

/-- The factor multiplying the twisted coefficient trace in the Lefschetz density. -/
def lefschetzTraceFactor (g : G) : ℂ :=
  LinearMap.det (1 - R.complexPProjection ∘ₗ (R.complexAdjoint g⁻¹).toLinearEquiv.toLinearMap ∘ₗ
    L ∘ₗ R.complexPInclusion)

theorem lefschetzDensity_eq_trace_mul_factor (F : HilbertRepresentation.{0, w₂} G)
    [FiniteDimensional ℂ F.Space] (T : F.Space →L[ℂ] F.Space) :
    R.lefschetzDensity F T L = (fun g => LinearMap.trace ℂ F.Space (F.action g ∘L T).toLinearMap) *
      lefschetzTraceFactor R L := by
  funext g
  exact congrArg (· * lefschetzTraceFactor R L g)
    (LinearMap.trace_mul_comm ℂ T.toLinearMap (F.action g).toLinearMap)

/-- The simultaneous trace and orbital identities, expressed in terms of the coefficient
trace function `t`. -/
def HasComplexLefschetzTest (t : G → ℂ) : Prop :=
  ∃ φ : R.biKFiniteTestFunctions, tsupport (φ : G → ℂ) ⊆ W ∧
    IrreducibleTraceAgreement.{0,0,w} R σ.inverseUnits.toMonoidHom μ φ
      (t * lefschetzTraceFactor R L) ∧
    (∀ δ : G, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → ¬ IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : A)) (twistedCentralizerLie σ δ) c),
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient (φ : G → ℂ) = 0) ∧
    (∀ δ : G, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : A)) (twistedCentralizerLie σ δ) c),
      ((O.centralizer univ).toReal : ℂ) * twistedOrbitalIntegral σ.inverseUnits δ O.quotient
        (φ : G → ℂ) = t δ)

private theorem orbital_zero (δ : G) (ν : Measure (Langlands.Induction.LeftQuotient
    (twistedCentralizer σ.inverseUnits δ))) : twistedOrbitalIntegral σ.inverseUnits δ ν 0 = 0 := by
  have he : twistedOrbitFunction σ.inverseUnits δ (0 : G → ℂ) = 0 := by
    funext q
    exact Quotient.inductionOn q fun _ => rfl
  rw [twistedOrbitalIntegral, he]
  exact integral_zero _ _

private theorem orbital_add (δ : G) (hr : ClozelRealPlace.IsRegular (σ.twistedNorm δ))
    (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
      (fun g => (g : A)) (twistedCentralizerLie σ δ) c) (φ ψ : R.biKFiniteTestFunctions) :
    twistedOrbitalIntegral σ.inverseUnits δ O.quotient (↑(φ + ψ) : G → ℂ) =
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ +
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient ψ := by
  let : O.centralizer.IsHaarMeasure := O.haar
  let : O.centralizer.IsMulRightInvariant := O.rightInvariant
  let : O.quotient.Regular := O.compatible.regular
  have hi (f : R.biKFiniteTestFunctions) :
      Integrable (twistedOrbitFunction σ.inverseUnits δ (f : G → ℂ)) O.quotient := by
    obtain ⟨hS, hC⟩ := R.mem_smoothTestFunctions.mp f.property.1
    let _ := moduleNormedRing A
    let _ := moduleNormedAlgebra A
    let _ := R.expChartedSpace
    exact UnitaryEulerPoincare.integrable_twistedOrbitFunction σ f hS.continuous hC δ hr _
  have he : twistedOrbitFunction σ.inverseUnits δ (↑(φ + ψ) : G → ℂ) =
      twistedOrbitFunction σ.inverseUnits δ (φ : G → ℂ) +
      twistedOrbitFunction σ.inverseUnits δ (ψ : G → ℂ) := by
    funext q
    exact Quotient.inductionOn q fun _ => rfl
  unfold twistedOrbitalIntegral
  rw [he]
  exact integral_add (hi φ) (hi ψ)

theorem HasComplexLefschetzTest.zero : HasComplexLefschetzTest.{w} σ R L μ μG W 0 := by
  refine ⟨0, ?_, ?_, ?_, ?_⟩
  · change tsupport (0 : G → ℂ) ⊆ W
    rw [tsupport_zero]
    exact empty_subset W
  · rw [zero_mul]
    intro V _ _ _ I _ _ _
    exact ⟨0, HasTwistedTraceOn.zero, HasTwistedTraceOn.zero⟩
  · intro δ _ _ c O
    exact orbital_zero σ δ O.quotient
  · intro δ _ _ c O
    exact (congrArg (fun z : ℂ => ((O.centralizer univ).toReal : ℂ) * z)
      (orbital_zero σ δ O.quotient)).trans (mul_zero _)

variable {σ R L μ μG W} in
theorem HasComplexLefschetzTest.add {t u : G → ℂ}
    (ht : HasComplexLefschetzTest.{w} σ R L μ μG W t)
    (hu : HasComplexLefschetzTest.{w} σ R L μ μG W u) :
    HasComplexLefschetzTest.{w} σ R L μ μG W (t + u) := by
  obtain ⟨φ, hs, ha, hn, he⟩ := ht
  obtain ⟨ψ, hs', ha', hn', he'⟩ := hu
  refine ⟨φ + ψ, (tsupport_add (φ : G → ℂ) (ψ : G → ℂ)).trans (union_subset hs hs'), ?_, ?_, ?_⟩
  · rw [add_mul]
    intro V hadm hirr hlen I hi IK hik
    obtain ⟨a, hφ, ht⟩ := ha V hadm hirr hlen I hi IK hik
    obtain ⟨b, hψ, hu⟩ := ha' V hadm hirr hlen I hi IK hik
    exact ⟨a + b, HasTwistedTraceOn.add hφ hψ, HasTwistedTraceOn.add ht hu⟩
  · intro δ hr hne c O
    rw [orbital_add σ R μG δ hr c O, hn δ hr hne c O, hn' δ hr hne c O, add_zero]
  · intro δ hr hell c O
    rw [orbital_add σ R μG δ hr c O, mul_add, he δ hr hell c O, he' δ hr hell c O, Pi.add_apply]

end Langlands.RealReductive
