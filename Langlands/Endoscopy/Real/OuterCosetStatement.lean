import Langlands.Endoscopy.Real.OuterCoset
import Mathlib.SetTheory.Cardinal.Finite

/-! # Extension and independence of the weighted coset evaluation -/

namespace Langlands.Endoscopy.Real

universe uC uA uG uV

/-- Existence and simple transitivity for the component-character fibre. -/
def ComponentCharacterExtensionStatement : Prop :=
  ∀ {C : Type uC} [CommGroup C] [Finite C] {A : Type uA} [Group A]
    (q : C →* A), Function.Surjective q → Nat.card A = 2 →
    ∀ η : q.ker →* ℂˣ, Nonempty (ComponentExtension q η) ∧
      ∀ ρ σ : ComponentExtension q η, ∃! χ : A →* ℂˣ, ρ.twist χ = σ

/-- Cancellation for a simultaneous twist. No order restriction is needed here. -/
def OuterCosetTwistStatement : Prop :=
  ∀ {C : Type uC} [Group C] {A : Type uA} [Group A] {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {q : C →* A} {η : q.ker →* ℂˣ}
    {α : A →* MulAut G} {π : Representation ℂ G V}
    (ρ : ComponentExtension q η) (P : SemidirectExtension α π) (χ : A →* ℂˣ) (s : C),
    SameCosetEvaluations ρ (ρ.twist χ) P (P.twist χ) s

/-- A supplied equivariant matching gives an extension and independence over its image. -/
def OuterCosetIndependenceStatement : Prop :=
  ∀ {C : Type uC} [CommGroup C] [Finite C] {A : Type uA} [Group A]
    {G : Type uG} [Group G] {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {q : C →* A} {η : q.ker →* ℂˣ} {α : A →* MulAut G} {π : Representation ℂ G V},
    Function.Surjective q → Nat.card A = 2 →
    ∀ M : ComponentExtension q η → SemidirectExtension α π, IsEquivariantMatching M →
      Nonempty (SemidirectExtension α π) ∧
      ∀ ρ σ : ComponentExtension q η,
        (∃! χ : A →* ℂˣ, ρ.twist χ = σ ∧ (M ρ).twist χ = M σ) ∧
        ∀ s : C, SameCosetEvaluations ρ σ (M ρ) (M σ) s

end Langlands.Endoscopy.Real
