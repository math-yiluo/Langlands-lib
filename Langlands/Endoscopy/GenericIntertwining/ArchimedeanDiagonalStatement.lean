import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonalProduct

/-! # Generic normalized intertwining for the diagonal Levi over the archimedean fields -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.HarmonicAnalysis _root_.MeasureTheory
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors
  SmoothModel SmoothModel.Component SmoothModel.PhaseCoordinate SmoothModel.RootSpectrum MatrixFrame

universe b

private local instance (n : ℕ) (K : Type) [RCLike K] : MeasurableSpace (GeneralLinear n K) := borel _
private local instance (n : ℕ) (K : Type) [RCLike K] : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

/-- Nonvanishing entire Jacquet families exist, and any such continuations obey the
upper Whittaker equation. The measure, cell and inducing form agree on both sides. -/
def FlagPair.UpperEquation {n : ℕ} {K : Type} [RCLike K]
    [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
    {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
    (P : FlagPair R completeLabel) (hU : R.toUnits = MonoidHom.id _)
    (ψ : UnitaryAdditiveCharacter K) (w : WeylLift P.pair P.pair)
    (π : HilbertRepresentation.{0,b} P.pair.leviSubgroup) (t : P.pair.ComplexDual)
    (A : w.Operator (onZero π) t) : Prop :=
  (∃ μ : Measure P.pair.nilradicalSubgroup, μ.IsHaarMeasure) ∧
  (∃ ℓ : π.Space →L[ℂ] ℂ, ‖ℓ‖ = 1) ∧
  ∀ (μ : Measure P.pair.nilradicalSubgroup) (hμ : μ.IsHaarMeasure)
    (ℓ : π.Space →L[ℂ] ℂ), ℓ ≠ 0 →
    let C := P.upperCell hU μ hμ
    let χ := P.upperCharacter hU ψ
    let Source := ∀ z, Whittaker.functionals _ χ (Ind P.pair (onZero π) z)
    let Target := ∀ z, Whittaker.functionals _ χ (Ind P.pair (w.act (onZero π)) z)
    (∃ (Ω : Source) (Ωw : Target),
      EntireJacquet C χ (onZero π) ℓ.toLinearMap Ω ∧
      EntireJacquet C χ (w.act (onZero π)) ℓ.toLinearMap Ωw ∧
      (∀ z, Ω z ≠ 0) ∧ (∀ z, Ωw z ≠ 0)) ∧
    ∀ (Ω : Source) (Ωw : Target),
      EntireJacquet C χ (onZero π) ℓ.toLinearMap Ω →
      EntireJacquet C χ (w.act (onZero π)) ℓ.toLinearMap Ωw →
      (Ωw (w.parameter t)).val.comp A.toLinearMap = (Ω t).val

/-- Theorem 1.8.1 for complete linear flags over the reals. -/
def RealDiagonalWhittaker : Prop :=
  ∀ (n : ℕ) (a : ℝˣ) (p : Equiv.Perm (Fin n))
    (π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup),
    π.IsIrreducible → π.IsUnitary →
    (glRealComplete n).Returns rfl rfl π (glRealTitsLift (complete_based p)) →
    let P := glRealComplete n
    let T := glRealDirections n
    (∃ δ : Fin n → RealCharacterData, P.HasDiagonalCharacters π (fun i => (δ i).character)) ∧
    ∀ δ : Fin n → RealCharacterData, P.HasDiagonalCharacters π (fun i => (δ i).character) →
      let t := P.entryParameter (fun i => (δ i).exponent)
      ∃! A, T.EntryValue p (glRealFrame completeLabel) (groundScale a)
          (fun z => realDiagonalProduct a p δ (P.entryCoordinates rfl rfl (z - t))) π t A ∧
        P.UpperEquation rfl (realScaledCharacter a) (T.lift p) π t A

/-- Theorem 1.8.1 for complete linear flags over the complex numbers with the trace character. -/
def ComplexDiagonalWhittaker : Prop :=
  ∀ (n : ℕ) (a : ℝˣ) (p : Equiv.Perm (Fin n))
    (π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup),
    π.IsIrreducible → π.IsUnitary →
    (glComplexComplete n).Returns rfl rfl π (glComplexTitsLift (complete_based p)) →
    let P := glComplexComplete n
    let T := glComplexDirections n
    (∃ δ : Fin n → ComplexCharacterData, P.HasDiagonalCharacters π (fun i => (δ i).character)) ∧
    ∀ δ : Fin n → ComplexCharacterData, P.HasDiagonalCharacters π (fun i => (δ i).character) →
      let t := P.entryParameter (fun i => (δ i).exponent)
      ∃! A, T.EntryValue p (glComplexFrame completeLabel) (complexLebesgueScale (realToComplex a))
          (fun z => complexDiagonalProduct a p δ (P.entryCoordinates rfl rfl (z - t))) π t A ∧
        P.UpperEquation rfl (complexScaledCharacter (realToComplex a)) (T.lift p) π t A

/-- The two archimedean diagonal Levi comparisons with ordinary or twisted return. -/
def DiagonalWhittaker : Prop := RealDiagonalWhittaker.{b} ∧ ComplexDiagonalWhittaker.{b}

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
