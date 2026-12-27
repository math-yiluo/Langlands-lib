import Langlands.Stabilization.Coefficient.SemisimpleCentralizer

/-! # Connected centralizers of semisimple normalizing matrices -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Langlands.Stabilization

/-- The matrix criterion used for the reductive kernel of a Weil extension. -/
def NoNormalUnipotents {n : ℕ} (H : Subgroup (ComplexGL n)) : Prop :=
  ∀ N : Subgroup H, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥

/-- Stability under conjugate transpose after changing basis by `c`. -/
def SelfAdjointAfter {n : ℕ} (c : ComplexGL n) (H : Subgroup (ComplexGL n)) : Prop :=
  ∀ g : ComplexGL n, c⁻¹ * g * c ∈ H → c⁻¹ * star g * c ∈ H

/-- The semisimple element can be in a twisted coset. The ambient group
and connected centralizer admit a common self-adjoint realization. -/
def TwistedCentralizerStatement : Prop :=
  (∀ {n : ℕ} (H : Subgroup (ComplexGL n)), (∀ g ∈ H, star g ∈ H) → NoNormalUnipotents H) ∧
  ∀ {n : ℕ} (H : Subgroup (ComplexGL n)), StandardModel.Algebraic H →
    IsConnected (H : Set (ComplexGL n)) → NoNormalUnipotents H →
    ∀ s : ComplexGL n, (∀ g ∈ H, s * g * s⁻¹ ∈ H) →
    Module.End.IsSemisimple (Matrix.toLin' s.val) → ∀ C : Subgroup (ComplexGL n),
    (C : Set (ComplexGL n)) = connectedComponentIn {g | g ∈ H ∧ s * g = g * s} 1 →
    StandardModel.Algebraic C ∧ NoNormalUnipotents C ∧
      ∃ c : ComplexGL n, SelfAdjointAfter c H ∧ SelfAdjointAfter c C

end Langlands.Endoscopy.MW
