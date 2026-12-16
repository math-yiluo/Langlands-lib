import Langlands.Endoscopy.Parameter.LocalGL

/-! # Conjugation invariance before passage to parameter classes -/

namespace Langlands.Endoscopy.Parameter

universe u

/-- Each of the defining tests on raw local parameter homomorphisms is
invariant under simultaneous conjugation of the image. -/
def ParameterConjugationStatement : Prop :=
  ∀ (k : LocalKind) (W : Type u) [Group W] [TopologicalSpace W] (N : ℕ),
    (∀ (φ φ' : LHom k W N) (g : ComplexGL N), (∀ x, g * φ x = φ' x * g) →
      (SemisimpleOnWeil (lWeil φ) ↔ SemisimpleOnWeil (lWeil φ')) ∧
      (Continuous (lWeil φ) ↔ Continuous (lWeil φ')) ∧
      (AlgebraicL φ ↔ AlgebraicL φ') ∧
      (BoundedOnWeil (lWeil φ) ↔ BoundedOnWeil (lWeil φ')) ∧
      (IsL φ ↔ IsL φ')) ∧
    (∀ (ψ ψ' : AHom k W N) (g : ComplexGL N), (∀ x, g * ψ x = ψ' x * g) →
      (SemisimpleOnWeil (aWeil ψ) ↔ SemisimpleOnWeil (aWeil ψ')) ∧
      (Continuous (aWeil ψ) ↔ Continuous (aWeil ψ')) ∧
      (AlgebraicA ψ ↔ AlgebraicA ψ') ∧
      (BoundedOnWeil (aWeil ψ) ↔ BoundedOnWeil (aWeil ψ')) ∧
      (IsRepresentation ψ ↔ IsRepresentation ψ') ∧ (IsA ψ ↔ IsA ψ'))

end Langlands.Endoscopy.Parameter
