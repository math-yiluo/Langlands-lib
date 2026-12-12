import Langlands.Representation.RealReductive.TwistedWeylIntegrationStatement
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # The whole-group orbital integral on the regular unitary locus -/

namespace Langlands.RealReductive

open Filter Set MeasureTheory Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.TraceFormula
open scoped ContDiff Matrix.Norms.L2Operator _root_.Topology

set_option autoImplicit false

variable {n : ℕ}

local notation "A" => MatrixAlgebra n
local notation "G" => ComplexGroup n
local notation "κ" => compactInvolution n
local notation "K" => AlgebraInvolution.unitary (compactInvolution n)
local notation "𝔭" => LinearMap.ker (LinearMap.id - AlgebraInvolution.linear (compactInvolution n))

variable (n) in
/-- A sequence with constant regular unitary orbital integrals and a compact density
limit identifies those orbital integrals with the class function in the density. -/
def ComplexLefschetzOrbitalLimitStatement : Prop :=
  ∀ (σ : AlgebraInvolution ℝ A) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : A, σ X () = J * star (X ()) * J) →
    ∀ (μG : Measure G), μG.IsHaarMeasure →
    ∀ (μK : Measure K), μK.IsHaarMeasure → IsProbabilityMeasure μK →
    ∀ (D : K → 𝔭 →ₗ[ℝ] 𝔭),
      (∀ k X, (D k X : A) = (X : A) + σ.twistLinear k.val X) →
    ∀ (χ : G → ℂ), Continuous χ →
      (∀ k l : K, IsTwistedConjugate K σ.inverseUnits k.val l.val → χ k.val = χ l.val) →
    ∀ (φ : G → ℂ), Continuous φ → HasCompactSupport φ →
    ∀ f : ℕ → G → ℂ, (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) →
      (∀ (i : ℕ) (k : K), ClozelRealPlace.IsRegular (σ.twistedNorm k.val) →
        (∫ x, f i (twistedConj σ.inverseUnits x k.val) ∂μG) =
          ∫ x, φ (twistedConj σ.inverseUnits x k.val) ∂μG) →
      (∀ b : G → ℂ,
        (∀ g : G, ∃ F : A → ℂ, ContDiffAt ℝ ∞ F g.val ∧
          ∀ᶠ h : G in 𝓝 g, b h = F h.val) →
        Tendsto (fun i => ∫ g, f i g * b g ∂μG) atTop
          (𝓝 (∫ k : K, Complex.ofReal (D k).det * χ k.val * b k.val ∂μK))) →
      ∀ k : K, ClozelRealPlace.IsRegular (σ.twistedNorm k.val) →
        (∫ x, φ (twistedConj σ.inverseUnits x k.val) ∂μG) = χ k.val

end Langlands.RealReductive
