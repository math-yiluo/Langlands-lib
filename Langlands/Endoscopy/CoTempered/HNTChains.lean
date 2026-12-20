import Langlands.Endoscopy.CoTempered.HNTRuns
import Langlands.Endoscopy.CoTempered.NeighborSign

/-! # The two classical derivative strings of Lemma 7.1.3 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints
open scoped Classical
universe u v w t j

namespace HNTChains
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) {W : Type w} (S : DerivativeSystem.{w,t} W) (b : W)

/-- Compare a negative GL head with the positive derivatives of a tempered class.
The relation records the current data after any number of full derivatives.
`allowed` restricts the lengths at which a comparison is required. -/
structure Link (allowed : ℕ → Prop) where
  rel : Multisegment → S.Rep → Prop
  step : ∀ a σ, rel a σ → ∀ (y : ℤ) (d : ℕ), allowed d → 2 ≤ d →
    2 * (x + (y : ℝ)) + (d : ℝ) = 1 →
    ∀ k a', Highest.{u,v} F T ρ x a y k a' →
      k ≤ (S.param σ).count (b,d) ∧
      ((b,d) ∈ S.param σ →
        (S.deriv b d σ ≠ none ↔ k = (S.param σ).count (b,d)) ∧
        ∀ σ', S.deriv b d σ = some σ' → rel a' σ')

/-- A realization on the distinguished line for the base class and all
highly non-tempered summands. The remaining cuspidal lines and the tempered
tail may enter through `L.rel`. -/
structure Data {S : DerivativeSystem.{w,t} W} (A : Setting.{w,t,j} S) where
  c : ℤ
  offset : 2 * (x + (c : ℝ)) + (A.n : ℝ) = 1
  a : Multisegment
  L : Link.{u,v,w,t} F T ρ x S A.b (fun _ => True)
  old : L.rel a A.σ₀
  added : ∀ π, A.IsHNT π → L.rel (a + doubled c (A.n / 2)) (A.dual π)

end HNTChains
open HNTChains

/-- The upper and lower strings on the tempered classes, with the odd empty
branch kept separate. The first two clauses also allow local comparison on
the ranges needed for a single string. -/
def HNTChainsStatement : Prop :=
  MixedPointsStatement.{u,v} → HNTRunsStatement.{u,v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) {W : Type w} (S : DerivativeSystem.{w,t} W),
    S.Criterion →
    (∀ (b : W) (n : ℕ) (σ τ : S.Rep) (a : Multisegment) (c : ℤ), 0 < n →
      2 * (x + (c : ℝ)) + (n : ℝ) = 1 →
      S.param τ = S.param σ + Multiset.replicate 2 (b,n) →
      (∀ (l : ℕ) (L : Link.{u,v,w,t} F T ρ x S b (fun d => n < d ∧ d ≤ n + 2*l)),
        L.rel a σ → L.rel (a + doubled c (n/2)) τ →
        (b,n+2*l) ∈ S.param σ →
        (∀ d, n < d → d < n + 2*l → (b,d) ∉ S.param σ) →
        S.chain b (n+2*l) l σ ≠ none → S.chain b (n+2*l) l τ ≠ none) ∧
      (∀ l ≤ n/2, ∀ L : Link.{u,v,w,t} F T ρ x S b (fun d => n - 2*l < d),
        L.rel a σ → L.rel (a + doubled c (n/2)) τ →
        (∀ d, n - 2*l < d → (b,d) ∉ S.param σ) → S.chain b n l τ ≠ none)) ∧
    (∀ A : Setting.{w,t,j} S, ∀ _H : Data.{u,v,w,t,j} F T ρ x A,
      (¬Even A.n → (∀ e, (A.b, e) ∉ A.φ₀) → ∃ π π', π ≠ π' ∧ A.IsHNT π ∧ A.IsHNT π') →
      A.Inputs)

end Langlands.Endoscopy.CoTempered
