import Langlands.Representation.RealReductive.EulerPoincareMeasure
import Langlands.Representation.RealReductive.InfinitesimalFactorialBound
import Langlands.Representation.RealReductive.KFiniteMultiplierStatement
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionStatement

/-! # The common trace and orbital test for a scalar Casimir -/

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
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "𝔭" => LinearMap.ker (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))

variable (n) in
/-- A coefficient with scalar Casimir admits one regularization with the compact-density trace
identity on scalar-character representations and the two regular twisted orbital formulas. -/
def ComplexLefschetzScalarFunctionStatement
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] : Prop :=
  ∀ (σ : AlgebraInvolution ℝ A) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : A, σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup A G), (∀ g, R.toUnits g = g) →
    (∀ a, R.dagger a = compactInvolution n a) →
    (∀ a : A, σ (R.dagger a) = R.dagger (σ a)) →
    (∀ k : R.maximalCompact, ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint k.val z = z) →
    KFiniteMultiplierStatement.{0, 0, w} R →
  ∀ (τ : R.SmoothKAutomorphism), τ.toMulEquiv = σ.inverseUnits →
    Function.Involutive τ.toMulEquiv →
  ∀ (D : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra), (∀ X, (D X : A) = -σ (X : A)) →
    (∀ X, τ.toMulEquiv (R.exp X) = R.exp (D X)) →
  ∀ (E : K → 𝔭 →ₗ[ℝ] 𝔭), (∀ k X, (E k X : A) = (X : A) + σ.twistLinear k.val X) →
  ∀ (B : R.CasimirForm), (∀ X Y, B.form (D X) (D Y) = B.form X Y) →
  ∀ {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ),
    InfinitesimalBound.IsAdapted Y s → B.IsAdaptedBasis Y s →
  ∀ hΩ : R.casimir Y s ∈ R.envelopingCenter,
  ∀ (F : HilbertRepresentation.{0, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space),
    (∀ g : G, θF ∘L F.action g = F.action (σ.inverseUnits g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ w₀ : ℂ, UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y s) =
      algebraMap ℂ (Module.End ℂ (harishChandraSpace R F.toFrechet)) w₀ →
    (∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, χ ⟨R.casimir Y s, hΩ⟩ = w₀) →
  ∀ (μ : Measure (⊤ : Subgroup G)), μ.IsHaarMeasure →
  ∀ (μG : Measure G), μG.IsHaarMeasure →
    Measure.map (fun g : (⊤ : Subgroup G) => (g : G)) μ = μG →
  ∀ W ∈ nhdsSet (K : Set G),
  ∃ φ : R.biKFiniteTestFunctions, tsupport (φ : G → ℂ) ⊆ W ∧
    (∀ (V : HilbertRepresentation.{0, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V.toFrechet))
        (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V.toFrechet)),
        IsHarishChandraModuleOf R V.toFrechet ρ dπ →
      ∀ (χ : R.envelopingCenter →ₐ[ℂ] ℂ), HasSpecifiedInfinitesimalCharacter R dπ χ →
      ∀ (I : V.Space →L[ℂ] V.Space)
        (T : harishChandraSpace R V.toFrechet ⊗[ℂ] harishChandraSpace R F.toFrechet →ₗ[ℂ]
          harishChandraSpace R V.toFrechet ⊗[ℂ] harishChandraSpace R F.toFrechet) (e : ℂ),
        R.HasTwistedEulerPoincare ρ dπ ρF dF (D.baseChange ℂ) T e →
        HasTwistedTraceOn V.action R.maximalCompact R.maximalCompactHaar
          (R.lefschetzDensity F θF (D.baseChange ℂ)) I e →
        HasTwistedTraceOn V.action ⊤ μ (φ : G → ℂ) I e) ∧
    (∀ δ : G, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → ¬ IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : A)) (twistedCentralizerLie σ δ) c),
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient (φ : G → ℂ) = 0) ∧
    (∀ δ : G, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → IsElliptic (σ.twistedNorm δ) →
      ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : A)) (twistedCentralizerLie σ δ) c),
      ((O.centralizer univ).toReal : ℂ) * twistedOrbitalIntegral σ.inverseUnits δ O.quotient
        (φ : G → ℂ) = LinearMap.trace ℂ F.Space (F.action δ ∘L θF).toLinearMap)

end Langlands.RealReductive
