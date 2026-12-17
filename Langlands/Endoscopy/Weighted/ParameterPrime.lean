import Langlands.Endoscopy.Weighted.FieldComparison
import Langlands.Endoscopy.Weighted.ToralLabel
import Langlands.Ngo.Nonstandard.RootScaling

/-! # Uniform prime exclusions for transport of toral parameters -/

noncomputable section
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- The divisors to exclude for the character maps, reflections and Weyl orders. -/
def parameterModulus {A B : BasedDatum} (ψ : Isogeny A B) : ℕ :=
  2 * (firstIndex ψ * secondIndex ψ) *
    (Nat.card A.datum.weylGroup * Nat.card B.datum.weylGroup)

/-- Unit tests on the value field of toral points or graded coefficients. -/
def ParameterUnits {A B : BasedDatum} (ψ : Isogeny A B) (K : Type*) [Field K] : Prop :=
  ToralUnits ψ K ∧ IsUnit (Nat.card A.datum.weylGroup : K) ∧
    IsUnit (Nat.card B.datum.weylGroup : K)

/-- Evaluate the positive root scale using integer casts, including in positive
characteristic. The denominator will be a unit. -/
def rootMultiplier (K : Type*) [Field K] (q : ℚ) : K := (q.num : K) / (q.den : K)

universe u v

/-- A field-independent nonzero integer suffices for the parameter and scale
comparisons. Root values are compared for every toral vector. -/
def ParameterPrimeStatement {A B : BasedDatum} (ψ : Isogeny A B)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type v} [Field k] [Finite k] {C : FieldFrame k F} (E : TameFrame C) : Prop :=
  0 < parameterModulus ψ ∧
  (¬ ringChar k ∣ parameterModulus ψ →
    GoodPrime ψ (ringChar (LocalField.ResidueField F)) ∧
    (¬ ringChar k ∣ Nat.card A.datum.weylGroup) ∧
    (¬ ringChar k ∣ Nat.card B.datum.weylGroup) ∧
    ParameterUnits ψ F ∧ ParameterUnits ψ E.tameField ∧
    ParameterUnits ψ (SeparableClosure F) ∧ ParameterUnits ψ (AlgebraicClosure k) ∧
    (∀ n : ℕ, ¬ ringChar k ∣ n → FML.ord F (n : F) = 0) ∧
    ∃ (σ : B.I ≃ A.I) (q : B.I → ℚ), ∀ j,
      ScalesRoot ψ (σ j) j (q j) ∧ (¬ ringChar k ∣ (q j).num.natAbs) ∧
      (¬ ringChar k ∣ (q j).den) ∧ FML.ord F (rootMultiplier F (q j)) = 0 ∧
      ∀ (h : ToralUnits ψ (SeparableClosure F)) (X : ToralPoint A (SeparableClosure F)),
        toralTransport ψ _ h X (B.datum.root j) =
          rootMultiplier (SeparableClosure F) (q j) * X (A.datum.root (σ j)))

end Langlands.Endoscopy.Weighted
