import Langlands.RingTheory.TwistedHattoriStallingsTrace
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Statement: additivity of the twisted Hattori–Stallings trace

Three clauses, for a ring `B` with a ring endomorphism `θ` and finitely generated projective
left `B`-modules: the trace of a sum of `θ`-semilinear endomorphisms is the sum of the traces;
the trace of an endomorphism of `P₁ × P₂` that preserves both summands is the sum of the traces
of its two components; and multiplying the values of `φ` by a central element `z` multiplies the
trace by `z`. The file states these and does not prove them.
-/

namespace Langlands

universe u v w

/-- Additivity of the twisted trace:

1. `tr_θ(φ + ψ) = tr_θ(φ) + tr_θ(ψ)`;
2. for `θ`-semilinear `φ₁` on `P₁`, `φ₂` on `P₂` and `φ` on `P₁ × P₂` with
   `φ (x₁, x₂) = (φ₁ x₁, φ₂ x₂)` (an endomorphism preserving both summands, with components
   `φ₁` and `φ₂`), `tr_θ(φ) = tr_θ(φ₁) + tr_θ(φ₂)`;
3. for `z` central in `B` and `θ`-semilinear `φ`, `ψ` with `ψ x = z • φ x` for all `x`,
   `tr_θ(ψ) = z · tr_θ(φ)`, where `z ·` is `TwistedCocentre.centralMul`. -/
def TwistedTraceAdditivityStatement : Prop :=
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (P : Type v) [AddCommGroup P] [Module B P]
      [Module.Finite B P] [Module.Projective B P] (φ ψ : P →ₛₗ[θ] P),
      twistedTrace (φ + ψ) = twistedTrace φ + twistedTrace ψ) ∧
  (∀ (B : Type u) [Ring B] (θ : B →+* B)
      (P₁ : Type v) [AddCommGroup P₁] [Module B P₁] [Module.Finite B P₁] [Module.Projective B P₁]
      (P₂ : Type w) [AddCommGroup P₂] [Module B P₂] [Module.Finite B P₂] [Module.Projective B P₂]
      (φ₁ : P₁ →ₛₗ[θ] P₁) (φ₂ : P₂ →ₛₗ[θ] P₂) (φ : (P₁ × P₂) →ₛₗ[θ] (P₁ × P₂)),
      (∀ x : P₁ × P₂, φ x = (φ₁ x.1, φ₂ x.2)) →
      twistedTrace φ = twistedTrace φ₁ + twistedTrace φ₂) ∧
  (∀ (B : Type u) [Ring B] (θ : B →+* B) (P : Type v) [AddCommGroup P] [Module B P]
      [Module.Finite B P] [Module.Projective B P] (z : B) (hz : ∀ b : B, b * z = z * b)
      (φ ψ : P →ₛₗ[θ] P), (∀ x : P, ψ x = z • φ x) →
      twistedTrace ψ = TwistedCocentre.centralMul θ z hz (twistedTrace φ))

end Langlands
