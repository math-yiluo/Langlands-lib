import Langlands.Stabilization.Local.TwistedTerms
import Langlands.Representation.Twist.ContinuousCharacterStatement

/-! # Open character kernels and powers in the fixed differential kernel -/

namespace Langlands.Stabilization.Local.FixedPower

open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted TwistedTerms

universe u v

/-- The two properties of the first torus used to choose a local norm
subgroup in the nonarchimedean case of Mœglin–Waldspurger X.9. -/
def Statement : Prop :=
  ∀ (D : BasedDatum.{0,0,0}) (θ : basedAutomorphisms D.datum D.base),
    (∀ {L : Type v} [Group L] [TopologicalSpace L] [NonarchimedeanGroup L]
      (χ : L →ₜ* First D θ), IsOpen (χ.toMonoidHom.ker : Set L)) ∧
    ∀ {Γ : Type u} [Group Γ] [Fintype Γ] (σ : Γ →* D.datum.Aut)
      (hσ : ∀ g, Commute (σ g) θ.val),
      ∃ n : ℕ, 0 < n ∧ ∀ z : First D θ,
        (terms D θ σ hσ).d z = 1 → (∀ g, (terms D θ σ hσ).first g z = z) →
        ∀ a : ℂˣ, ‖(a : ℂ)‖ ≠ 1 →
        ∃ φ : ℂˣ →ₜ* First D θ,
          (∀ g b, (terms D θ σ hσ).first g (φ b) = φ b) ∧
          (∀ b, (terms D θ σ hσ).d (φ b) = 1) ∧ φ a ^ n = z ^ n

end Langlands.Stabilization.Local.FixedPower
