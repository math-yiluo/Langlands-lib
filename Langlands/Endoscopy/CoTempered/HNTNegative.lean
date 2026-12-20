import Langlands.Endoscopy.CoTempered.HNTChains
import Langlands.Endoscopy.CoTempered.MixedOccurrence
import Langlands.Endoscopy.CoTempered.JacquetSpectrum

/-! # Comparing the order of a negative derivative with a tempered block count -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints MixedEndpoint MixedOccurrence HNTChains
open scoped Classical
universe u v w t j i o r

/-- A GL extraction realized by a constituent and a matching vanishing bound
on the negative side gives the one-step comparison on the tempered side.
The full positive power is read from the packet calculation at a marked block. -/
def HNTNegativeStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) {W : Type w}
    (X : JacquetSpectrum.{w,t,j} W) (b : W) (allowed : ℕ → Prop)
    (N : ℕ → Module.End ℕ (X.U →₀ ℕ)) (A : Equiv.Perm X.U)
    (H : Negative.{u,v,j} F T ρ x N allowed),
    (∀ d, allowed d → 2 ≤ d → ECR.AubertDerivative A (N d) (X.jac b d)) →
    (∀ a z, H.rel a z → ∀ (y : ℤ) (d : ℕ), allowed d → 2 ≤ d →
      2 * (x + (y : ℝ)) + (d : ℝ) = 1 →
      ∀ k a', Highest.{u,v} F T ρ x a y k a' → (N d ^ (k+1)) (atom z) = 0) →
    (∀ σ d, allowed d → 2 ≤ d → X.power b d σ ((X.param σ).count (b,d) + 1) = 0) →
    (∀ σ d, allowed d → 2 ≤ d → (b,d) ∈ X.param σ →
      Nonempty (X.Top.{w,t,j,i,o,r} σ b d)) →
    ∃ L : Link.{u,v,w,t} F T ρ x X.system b allowed,
      ∀ a σ, L.rel a σ ↔ H.rel a (A.symm (X.code σ))

end Langlands.Endoscopy.CoTempered
