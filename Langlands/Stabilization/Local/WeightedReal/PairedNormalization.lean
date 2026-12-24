import Langlands.Stabilization.Local.WeightedReal.RegularWeight
import Langlands.TraceFormula.Ordinary.WeightedCharacter.OperatorNormalization

/-! # Paired intertwiners from unitary normalizations at a regular point -/

noncomputable section

open Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace PairedNormalization

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : Submodule ℝ E) (A : Finset E) (r : E → ℂ → ℂ)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (x : StrongDual ℝ a)

/-- Product of the rank-one factors on the roots changing sign. -/
def rootProduct (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ A, if α ∈ S then onRootLine a r x α (Λ (restrictedRoot a α)) else 1

/-- Restore the forward normalizing factors. -/
def forward (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] K S :=
  rootProduct a A r x S Λ • (N S (x + Λ)).toLinearIsometry.toContinuousLinearMap

/-- Restore the opposite factors on the inverse unitary map, in the same coordinates. -/
def backward (S : Finset E) (Λ : StrongDual ℝ a) : K S →L[ℂ] H :=
  rootProduct a A r x S Λ • (N S (x + Λ)).symm.toLinearIsometry.toContinuousLinearMap

end PairedNormalization

open PairedNormalization in
/-- Regularity and agreement with the ordinary µ normalization on a compact type. -/
def PairedNormalizationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (A : Finset E), A ⊆ R →
    ∀ (r s : E → ℂ → ℂ) {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)]
    [∀ S, InnerProductSpace ℂ (K S)] (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S),
    RankOneTransitions R a N → ∀ x ∈ regularAxis a A r s,
    (∀ S ∈ parabolics R a,
      AnalyticAt ℝ (fun Λ => (N S (x + Λ)).toLinearIsometry.toContinuousLinearMap) 0 ∧
      AnalyticAt ℝ (fun Λ => (N S (x + Λ)).symm.toLinearIsometry.toContinuousLinearMap) 0) →
    let J := forward a A r N x
    let J' := backward a A s N x
    RegularWeight.RegularData R a J J' ∧
    RegularWeight.chamber a J J' = regularBlock a A r s N x 1 1 ∧
    RegularWeight.weight R a J J' = limitOp R a (regularBlock a A r s N x 1 1)

end Langlands.Stabilization.Local.WeightedReal
