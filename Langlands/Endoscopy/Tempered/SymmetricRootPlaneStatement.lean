import Langlands.Endoscopy.Tempered.WeilTransferStatement
import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.LocalField.FiniteExtension

/-! # The norm plane of a symmetric root -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField TransferFactor

open Classical in
/-- A single symmetric root gives the same sign for the transfer factor and for
rescaling the norm plane over the field of the unordered pair. -/
def SymmetricRootPlaneStatement : Prop :=
  ∀ {F K X : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsGalois F K] [AddCommGroup X]
    (ρ : Representation ℤ (K ≃ₐ[F] K) X) (R : Finset X), IsGaloisRootSet ρ R →
    ∀ A, IsADatum ρ R A → ∀ α ∈ R, IsSymmetric ρ α →
      ∃ E : IntermediateField F K,
        (∀ x : K, x ∈ E ↔ ∀ σ : K ≃ₐ[F] K, ρ σ α = α ∨ ρ σ α = -α → σ x = x) ∧
        ∃ _ : FiniteDimensional F E,
          letI := LocalField.FiniteExtension.normedField F E
          letI := LocalField.FiniteExtension.valuativeRel F E
          letI := LocalField.FiniteExtension.isLocalField F E
          ∃ d : Eˣ, ((d : E) : K) = (A α : K) ^ 2 ∧ ¬ IsSquare (d : E) ∧
            ∀ b ∈ pmRootFieldUnits ρ α, ∃ t : Eˣ, ((t : E) : K) = (b : K) ∧
              (IsRootNorm ρ α b ↔ ∃ x y : E, x ^ 2 - (d : E) * y ^ 2 = (t : E)) ∧
              let ε : ℤˣ := if IsRootNorm ρ α b then 1 else -1
              hilbertSymbol E d t = ε ∧
              ∀ χ : UnitaryAdditiveCharacter E,
                RootRescaling (normPlaneCharacter χ d) (normPlaneCharacter (χ.scale t) d) ε

end Langlands.Endoscopy.Tempered
