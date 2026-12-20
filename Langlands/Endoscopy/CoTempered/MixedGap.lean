import Langlands.Endoscopy.CoTempered.MixedEndpoint
import Langlands.Endoscopy.CoTempered.JacquetSpectrum

/-! # Divided second derivatives across a gap of the tempered parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedEndpoint
open scoped Classical
universe w v a i o r

namespace MixedGap

/-- Apply the divided second derivatives at `d + 2*l, …, d + 2`, in that order. -/
def descend {U : Type a} (Q : ℕ → Module.End ℕ (U →₀ ℕ)) (d : ℕ) : ℕ → Module.End ℕ (U →₀ ℕ)
  | 0 => 1
  | l+1 => descend Q d l * Q (d + 2*(l+1))

/-- Single-step data on the line `b`. The full centered segment acts by `G e`.
The fixed mixed standard module operator `L` has endpoints below the gap. -/
structure Steps {W : Type w} (X : JacquetSpectrum.{w,v,a} W) (b : W) (n d : ℕ)
    (G Q : ℕ → Module.End ℕ (X.U →₀ ℕ)) (L : Module.End ℕ (X.U →₀ ℕ))
    (σ : X.Rep) (T : X.U) : Prop where
  param : ∀ e, d ≤ e → e ≤ n → e % 2 = d % 2 → ∀ τ,
    G e (atom (X.code σ)) (X.code τ) ≠ 0 → X.param τ = X.param σ + Multiset.replicate 2 (b,e)
  top : ∀ e, d ≤ e → e ≤ n → e % 2 = d % 2 → ∀ τ, (b,e) ∈ X.param τ →
    Nonempty (X.Top.{w,v,a,i,o,r} τ b e)
  absent : ∀ e, d < e → e ≤ n → e % 2 = d % 2 → (b,e) ∉ X.param σ
  reduced : ∀ e, d < e → e ≤ n → e % 2 = d % 2 → X.jac b e (atom (X.code σ)) = 0
  mixed : ∀ e, d < e → e ≤ n → e % 2 = d % 2 → X.jac b e (atom T) = 0
  pair : ∀ e, d < e → e ≤ n → e % 2 = d % 2 →
    ∃ U V, ECR.PairDerivative (X.jac b e) (G e) U V (G (e-2))
  divided : ∀ e, d < e → e ≤ n → e % 2 = d % 2 → ∀ v, (X.jac b e ^ 2) v = 2 • Q e v
  commute : ∀ e, d < e → e ≤ n → e % 2 = d % 2 → ∀ v, X.jac b e (L v) = L (X.jac b e v)

end MixedGap
open MixedGap

/-- A run of nonzero divided derivatives on a constituent of a standard
module forces the tempered chain. When the bottom block is also absent,
the same calculation supplies the gap identities of the mixed endpoint. -/
def MixedGapStatement : Prop :=
  ∀ {W : Type w} (X : JacquetSpectrum.{w,v,a} W) (b : W) (n d : ℕ)
    (G Q : ℕ → Module.End ℕ (X.U →₀ ℕ)) (L : Module.End ℕ (X.U →₀ ℕ))
    (σ : X.Rep) (T : X.U),
    2 ≤ d → d ≤ n → n % 2 = d % 2 → Steps.{w,v,a,i,o,r} X b n d G Q L σ T →
    let P := descend Q d ((n-d)/2)
    ((b,d) ∉ X.param σ → Gap X.system b n d X.code (X.jac b d) (G d) L (G n) P (X.code σ) T) ∧
    (∀ τ η, G n (atom (X.code σ)) (X.code τ) ≠ 0 → L (atom (X.code τ)) η ≠ 0 →
      P (atom η) ≠ 0 → X.system.chain b n ((n-d)/2) τ ≠ none)

end Langlands.Endoscopy.CoTempered
