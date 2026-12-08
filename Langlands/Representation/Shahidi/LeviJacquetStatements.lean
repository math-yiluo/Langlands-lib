import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.Shahidi.JacquetStatements

/-!
# Stabilization and existence of the local coefficient for Levi-stabilized Jacquet integrals

The statements `ShahidiJacquetStabilizationStatement`,
`ShahidiLocalCoefficientExistenceStatement` and `ShahidiJacquetAndCoefficientStatement`
restated with the Jacquet integrals stabilized relative to the upper unipotent group of
the Levi subgroup normalizing the integrated radical. Binders, universes and hypotheses
are those of the published statements; only the Jacquet and local-coefficient predicates
are replaced.
-/

noncomputable section

namespace Langlands.PadicField.TopologicalData

open Langlands.Shahidi MeasureTheory HarmonicAnalysis Whittaker RankinSelberg

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable (m n : ℕ)

/-- Shahidi (1984), (0.2) and the paragraph after (1.1), for Levi-stabilized Jacquet
integrals: both induced Jacquet integrals stabilize relative to the Levi unipotent groups
`N_(n+1) × N_(m+1)` and `N_(m+1) × N_(n+1)`, and define nonzero standard Whittaker
functionals at every complex parameter. The two Haar measures are kept explicit and
independent. -/
def LeviShahidiJacquetStabilizationStatement : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier), T.additiveConductor ψ = 0 →
  ∀ (νJ νJ' : AdditiveHaarMeasure F.Carrier),
  ∀ (V₁ V₂ : Type uV) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂),
    IsGeneric ψ m π₁ → IsGeneric ψ n π₂ →
    ∀ ℓ₁ ∈ glFunctionals ψ m π₁, ∀ ℓ₂ ∈ glFunctionals ψ n π₂,
      ℓ₁ ≠ 0 → ℓ₂ ≠ 0 → ∀ s : ℂ,
      (∃ Λ : T.ShahidiSourceSpace (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ →ₗ[ℂ] ℂ,
        T.IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂
          (rectangularMeasure νJ (n + 1) (m + 1)) Λ ∧
        Λ ∈ glFunctionals ψ (m + 1 + n)
          (T.shahidiSource (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂) ∧ Λ ≠ 0) ∧
      (∃ Λ' : T.ShahidiTargetSpace (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂ →ₗ[ℂ] ℂ,
        T.IsLeviTargetJacquetFunctional s π₁ π₂ ψ ℓ₁ ℓ₂
          (rectangularMeasure νJ' (m + 1) (n + 1)) Λ' ∧
        Λ' ∈ glFunctionals ψ (m + 1 + n)
          (T.shahidiTarget (Nat.add_one_pos m) (Nat.add_one_pos n) s π₁ π₂) ∧ Λ' ≠ 0)

/-- The rational existence assertion for (0.3) with Levi-stabilized Jacquet integrals,
with all three Haar measures explicit. Existence includes the analytic nonzero and
rationality input beyond multiplicity one. It does not assert the normalized gamma
comparison. -/
def LeviShahidiLocalCoefficientExistenceStatement : Prop :=
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := borel F.Carrier
  ∀ (ψ : UnitaryAdditiveCharacter F.Carrier), T.additiveConductor ψ = 0 →
  ∀ (ν νJ νJ' : AdditiveHaarMeasure F.Carrier),
  ∀ (V₁ V₂ : Type uV) [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
    (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂),
    IsGeneric ψ m π₁ → IsGeneric ψ n π₂ →
    ∃ C : RatFunc ℂ, T.IsLeviShahidiLocalCoefficient π₁ π₂ ψ
      (rectangularMeasure ν (n + 1) (m + 1))
      (rectangularMeasure νJ (n + 1) (m + 1))
      (rectangularMeasure νJ' (m + 1) (n + 1)) C

/-- The three analytic obligations for the local-coefficient framework with
Levi-stabilized Jacquet integrals: stabilization, the published induced Whittaker
multiplicity one (which involves no Jacquet integral), and existence of the local
coefficient. This conjunction assumes none of its component statements. -/
def LeviShahidiJacquetAndCoefficientStatement : Prop :=
  T.LeviShahidiJacquetStabilizationStatement.{uF, uV} m n ∧
  T.ShahidiInducedWhittakerMultiplicityOneStatement.{uF, uV} m n ∧
  T.LeviShahidiLocalCoefficientExistenceStatement.{uF, uV} m n

end Langlands.PadicField.TopologicalData
