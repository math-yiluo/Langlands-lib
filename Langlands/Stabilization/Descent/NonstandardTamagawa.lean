import Langlands.Stabilization.Descent.PinnedCentreLocalization

/-! # The Tamagawa factor for a Levi of a simply connected group -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Coefficient Endoscopy Endoscopy.Nonstandard Endoscopy.Parameter Endoscopy.LocalDuality

/-- The simple coroot basis gives permutation characters on the dual Levi
centre. The component and localization factors in VII.9.5 are both one. -/
def NonstandardTamagawaStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (D : BasedDatum.{0,0,0})
    (s : Gal(AlgebraicClosure F/F) →* basedAutomorphisms D.datum D.base),
    IsOpen (s.ker : Set Gal(AlgebraicClosure F/F)) →
    Submodule.span ℤ (D.datum.coroot '' D.simple) = ⊤ →
    ∀ (S : Set D.I), S ⊆ D.simple → (∀ g i, i ∈ S → (s g).val.indexEquiv i ∈ S) →
    ∀ {W : Type*} [Group W] {n : ℕ} {π : W →* Gal(AlgebraicClosure F/F)}
      {B : Subgroup (ComplexGL n × W)} {Z : Subgroup (ComplexGL n)}
      (A : CentreModel π B Z) (p : D.Y →ₗ[ℤ] A.M),
      (∀ g y, p (pinnedTorusAction D s g y) = A.ρ g (p y)) →
      Function.Surjective p → LinearMap.ker p = Submodule.span ℤ (D.datum.coroot '' S) →
      (∃ b : Module.Basis ↥(D.simple \ S) ℤ A.M,
        (∀ i, b i = p (D.datum.coroot i)) ∧ ∀ g i, ∃ j, A.ρ g (b i) = b j) ∧
      Nat.card (Components A.ρ) = 1 ∧ A.kernelOrder = 1 ∧ A.tau = 1

end Langlands.Stabilization.Descent.Nonstandard
