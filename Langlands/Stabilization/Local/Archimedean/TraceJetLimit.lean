import Langlands.Stabilization.Local.Archimedean.WeylTrace
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Limits of the integrated trace expansion at finite differentiability -/
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped ContDiff Topology
namespace Langlands.Stabilization.Local.Archimedean

namespace WeylTrace
variable {F : Type} {S : AffineSpectrum.{0,0,0,0} F} (U : WeylTrace S)

/-- Uniform Cauchy criterion in the derivatives through order `m`, plane by plane. -/
def CauchyJets (m : ℕ) (u : ℕ → S.Coeff) : Prop :=
  let _ := U.norm
  let _ := U.space
  ∀ i, ∀ j ≤ m, UniformCauchySeqOn
    (fun n => iteratedFDeriv ℝ j (u n i)) atTop Set.univ

/-- Uniform convergence including the derivatives through order `m`. -/
def JetLimit (m : ℕ) (u : ℕ → S.Coeff) (v : S.Coeff) : Prop :=
  let _ := U.norm
  let _ := U.space
  ∀ i, ContDiff ℝ m (v i) ∧ (∃ C : ℝ, ∀ x, ‖v i x‖ ≤ C) ∧
    TendstoUniformly (fun n => u n i) (v i) atTop ∧ ∀ j ≤ m,
      TendstoUniformly (fun n => iteratedFDeriv ℝ j (u n i)) (iteratedFDeriv ℝ j (v i)) atTop

end WeylTrace

/-- The limiting argument of IX.8.7 (3) for an approximating sequence of
auxiliary tests, assuming the Cauchy criterion furnished by (4). -/
def TraceJetLimitStatement : Prop :=
  ∀ {F T : Type} {S : AffineSpectrum.{0,0,0,0} F} (U : WeylTrace S)
    (P : TraceControl T) (J : T → F → ℂ) (u : T → S.Coeff),
    U.columns.FiniteSupport → (∀ f i, Integrable (S.χ f i) (S.μ i)) → U.Solution P J u →
    ∀ (m : ℕ) (φ : ℕ → T) (L : F → ℂ),
    U.CauchyJets m (u ∘ φ) → (∀ f, Tendsto (fun n => J (φ n) f) atTop (𝓝 (L f))) →
    ∃ v, U.JetLimit m (u ∘ φ) v ∧ S.Symmetric v ∧ S.Represents v L

end Langlands.Stabilization.Local.Archimedean
