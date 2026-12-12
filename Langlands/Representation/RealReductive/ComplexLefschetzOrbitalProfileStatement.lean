import Langlands.Representation.RealReductive.CasimirMultiplier
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthStatement
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-! # Dependence of regular twisted orbital integrals on a Casimir profile -/

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace

set_option autoImplicit false

universe w

local notation "G[" n "]" => ComplexGroup n
local notation "𝔸[" n "]" => MatrixAlgebra n

/-- For a compact density whose Casimir derivative is scalar modulo twisted commutators,
a regular twisted orbital integral of its regularization depends only on the transform at
that scalar. A normalized regularization vanishes on a nonelliptic orbit if normalized
profiles of arbitrarily small radius exist. -/
def ComplexLefschetzOrbitalProfileStatement (n : ℕ)
    [MeasurableSpace (⊤ : Subgroup G[n])] [BorelSpace (⊤ : Subgroup G[n])] : Prop :=
  ∀ (σ : AlgebraInvolution ℝ 𝔸[n]) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : 𝔸[n], σ X () = J * star (X ()) * J) →
  ∀ (R : RealReductiveGroup 𝔸[n] G[n]), R.maximalCompact = (compactInvolution n).unitary →
    (∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G[n]) z = z) →
  ∀ (τ : R.SmoothKAutomorphism), τ.toMulEquiv = σ.inverseUnits →
    Function.Involutive τ.toMulEquiv →
  ∀ (μ : Measure (⊤ : Subgroup G[n])), μ.IsHaarMeasure →
  ∀ (Ω : R.envelopingCenter) (w₀ : ℂ)
    (M : CasimirMultiplier → R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions),
    (∀ α a b, (M α (a * b) : G[n] → ℂ) = R.leftConvolution a (M α b) ∧
      (M α (b * a) : G[n] → ℂ) = R.rightConvolution (M α b) a) →
    (∀ β α : CasimirMultiplier,
      (∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        α.transform (χ Ω) = (χ Ω - w₀) * β.transform (χ Ω)) →
      ∀ a, (M α a : G[n] → ℂ) =
        R.leftConvolution (R.envelopingTestAction Ω.val) (M β a) - w₀ • (M β a : G[n] → ℂ)) →
  ∀ h : G[n] → ℂ, R.IsKFiniteDensity h →
  ∀ a b : R.kFiniteDistributionAlgebra,
    a.val = R.densityOperator h → b.val = R.envelopingTestAction Ω.val * a.val →
    b - w₀ • a ∈ Langlands.twistedCommutatorSubgroup R.kFiniteDistributionAlgebra
      τ.distributionTransport →
    (∀ (V : HilbertRepresentation.{0, w} G[n]), IsAdmissibleLC V.action R.maximalCompact →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ →
        ∀ α (T : V.Space →L[ℂ] V.Space),
          HasIntegratedOperator V.action ⊤ μ (M α a : G[n] → ℂ) T →
          ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
            R.IsDistributionActionValue V.action a.val (x : V.toFrechet.Space) y →
              T (x : V.toFrechet.Space) = α.transform (χ Ω) • y) →
  ∀ (μG : Measure G[n]) (δ : G[n]), ClozelRealPlace.IsRegular (σ.twistedNorm δ) →
  ∀ (c : ℝ) (O : ClozelRealPlace.OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
    (fun g => (g : 𝔸[n])) (twistedCentralizerLie σ δ) c),
    (∀ α β : CasimirMultiplier, α.transform w₀ = β.transform w₀ →
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient (M α a) =
        twistedOrbitalIntegral σ.inverseUnits δ O.quotient (M β a)) ∧
    (¬ IsElliptic (σ.twistedNorm δ) →
      ∀ B : R.CasimirForm,
        (∀ α a, tsupport (M α a : G[n] → ℂ) ⊆ R.cartanTube B α.radius) →
        (∀ ε : ℝ, 0 < ε →
          ∃ β : CasimirMultiplier, β.radius < ε ∧ β.transform w₀ = 1) →
        ∀ α : CasimirMultiplier, α.transform w₀ = 1 →
          twistedOrbitalIntegral σ.inverseUnits δ O.quotient (M α a) = 0)

end Langlands.RealReductive
