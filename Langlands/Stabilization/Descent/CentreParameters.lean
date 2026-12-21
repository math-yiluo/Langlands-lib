import Langlands.Stabilization.Descent.TorusParameter
import Langlands.Endoscopy.LocalDuality.Components

/-! # Fixed centre parameters in relative torus coordinates -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.LocalDuality Multiplicative Representation

/-- The passage to the relative torus in MW I.3.3 (2). Here `H` acts through
Galois automorphisms, `a` is the twist and `i` includes the relative characters
in those of the Levi centre. -/
def CentreParametersStatement : Prop :=
  ∀ {Γ X M I : Type*} [Group Γ] [Finite Γ] [AddCommGroup X] [AddCommGroup M]
    [Finite I] (ρ : Representation ℤ Γ X) (σ : Representation ℤ Γ M)
    (b : Module.Basis I ℤ X) (i : X →ₗ[ℤ] M),
    Function.Injective i → (∀ g x, i (ρ g x) = σ g (i x)) →
    (∀ g j, ∃ k, ρ g (b j) = b k) →
    ∀ (H : Subgroup Γ) [H.Normal] (a : Γ),
    let τ := ρ.comp H.subtype
    let T := fixedDual (σ.comp H.subtype)
    ∀ θ : Coinvariants τ ≃ₗ[ℤ] Coinvariants τ,
    (∀ x, θ (Coinvariants.mk τ x) = Coinvariants.mk τ (ρ a x)) →
    let d := 1 - θ.toLinearMap
    Module.Free ℤ (Coinvariants τ) ∧ Module.Finite ℤ (Coinvariants τ) ∧
    (∀ y, d (d y) = 0 → d y = 0) ∧
    ∃ r : T →* (Multiplicative (Coinvariants τ) →* ℂˣ),
      (∀ t x, r t (ofAdd (Coinvariants.mk τ x)) = t.val (ofAdd (i x))) ∧
      Function.Surjective r ∧
      (∀ t : T, (∀ m, t.val (ofAdd (σ a m)) = t.val (ofAdd m)) → r t ∈ torusFixed θ) ∧
      (∀ s : torusFixed θ, ∃ t : T, (∀ m, t.val (ofAdd (σ a m)) = t.val (ofAdd m)) ∧
        r t = s.val) ∧
      ∀ t u : T,
        QuotientGroup.mk' (torusDifference θ).range (r t) =
          QuotientGroup.mk' (torusDifference θ).range (r u) ↔
        ∃ v w : T, (∀ x, w.val (ofAdd (i x)) = 1) ∧
          ∀ m, t.val (ofAdd m) / u.val (ofAdd m) =
            w.val (ofAdd m) * (v.val (ofAdd m) / v.val (ofAdd (σ a m)))

end Langlands.Stabilization.Descent
