import Langlands.Representation.RealReductive.ComplexLefschetzOrbitalLimitStatement
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.Instances.Unitary

/-! # The regular elliptic orbital integral from a compact density -/

namespace Langlands.RealReductive

open Filter Set MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped ContDiff Manifold Matrix.Norms.L2Operator _root_.Topology

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace
attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

/-- Smoothness for the exponential charts with the module norm on the ambient algebra. -/
abbrev RealReductiveGroup.IsExpSmoothComplex {𝔸 G : Type*}
    [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (b : G → ℂ) : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ b

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "𝔭" => LinearMap.ker (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))

variable (n) in
/-- A compact density limit determines the mass-normalized orbital integral of the fixed
test on every regular elliptic twisted orbit. -/
def ComplexLefschetzDensityLimitStatement : Prop :=
  ∀ (σ : AlgebraInvolution ℝ A) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : A, σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup A G), (∀ g, R.toUnits g = g) → R.maximalCompact = K →
  ∀ (μG : Measure G), μG.IsHaarMeasure →
  ∀ (D : K → 𝔭 →ₗ[ℝ] 𝔭),
    (∀ k X, (D k X : A) = (X : A) + σ.twistLinear k.val X) →
  ∀ (χ : G → ℂ), Continuous χ →
    (∀ g h, IsTwistedConjugate ⊤ σ.inverseUnits g h → χ g = χ h) →
  ∀ h : G → ℂ, (∀ k : K, h k.val = Complex.ofReal (D k⁻¹).det * χ k.val) →
  ∀ (φ : G → ℂ), Continuous φ → HasCompactSupport φ →
  ∀ f : ℕ → G → ℂ, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
    (∀ (i : ℕ) (k : K), ClozelRealPlace.IsRegular (σ.twistedNorm k.val) →
      ∀ ν : Measure (LeftQuotient (twistedCentralizer σ.inverseUnits k.val)),
        IsFiniteMeasureOnCompacts ν →
        (∀ g : G, MeasurePreserving (rightTranslate (twistedCentralizer σ.inverseUnits k.val) g)
          ν ν) →
        twistedOrbitalIntegral σ.inverseUnits k.val ν (f i) =
          twistedOrbitalIntegral σ.inverseUnits k.val ν φ) →
    (∀ b : G → ℂ, R.IsExpSmoothComplex b →
      Tendsto (fun i => ∫ g, f i g * b g ∂μG)
        atTop (𝓝 (∫ k : R.maximalCompact, h k.val * b k.val ∂R.maximalCompactHaar))) →
  ∀ δ : G, ClozelRealPlace.IsRegular (σ.twistedNorm δ) → IsElliptic (σ.twistedNorm δ) →
    ∀ (c : ℝ) (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
      (fun g => (g : A)) (twistedCentralizerLie σ δ) c),
      ((O.centralizer univ).toReal : ℂ) * twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ =
        χ δ

end Langlands.RealReductive
