import Langlands.Endoscopy.CoTempered.HNTRuns
import Langlands.Endoscopy.CoTempered.MixedEndpoint
import Langlands.Endoscopy.ECR.AubertDerivative

/-! # Nonvanishing through the last length of the mixed string -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints MixedEndpoint
universe u v w
namespace MixedOccurrence

variable {U : Type w}

/-- Undivided second derivatives at lengths `t + 2*l, …, t + 2` in that order. -/
def above (D : ℕ → Module.End ℕ (U →₀ ℕ)) (t : ℕ) : ℕ → Module.End ℕ (U →₀ ℕ)
  | 0 => 1
  | l+1 => above D t l * D (t + 2*(l+1)) ^ 2

/-- The negative GL head and its classical subrepresentation. An embedding
of the GL head obtained by a highest derivative gives a constituent of the
negative classical Jacquet module with the shortened GL data. -/
structure Negative {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) (N : ℕ → Module.End ℕ (U →₀ ℕ))
    (allowed : ℕ → Prop) where
  rel : Multisegment → U → Prop
  extract : ∀ a z, rel a z → ∀ (y : ℤ) (e : ℕ), allowed e → 2 ≤ e →
    2 * (x + (y : ℝ)) + (e : ℝ) = 1 →
    ∀ k a', Highest.{u,v} F T ρ x a y k a' →
    ∃ z', rel a' z' ∧ (N e ^ k) (atom z) z' ≠ 0

end MixedOccurrence
open MixedOccurrence

/-- For the old and new negative data, vanishing on the old dual at and
above `t` forces a run on the new dual down to and including `t`. The last
clause permits the preceding steps to be expressed by a divided operator. -/
def MixedOccurrenceStatement : Prop :=
  MixedPointsStatement.{u,v} → HNTRunsStatement.{u,v} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (ρ : T.CuspidalDatum.{max u v,u}) (x : ℝ) {U : Type w}
    (N D : ℕ → Module.End ℕ (U →₀ ℕ)) (A : Equiv.Perm U) (n t : ℕ)
    (H : Negative.{u,v,w} F T ρ x N (fun e => t ≤ e))
    (a : Multisegment) (c : ℤ) (z w : U),
    2 ≤ t → t ≤ n → n % 2 = t % 2 → 2 * (x + (c : ℝ)) + (n : ℝ) = 1 →
    H.rel a z → H.rel (a + doubled c (n/2)) w →
    (∀ e, t ≤ e → ECR.AubertDerivative A (N e) (D e)) →
    (∀ e, t ≤ e → e % 2 = t % 2 → D e (atom (A z)) = 0) →
    (D t ^ 2) (above D t ((n-t)/2) (atom (A w))) ≠ 0 ∧
    ∀ P : Module.End ℕ (U →₀ ℕ),
      above D t ((n-t)/2) (atom (A w)) = 2 ^ ((n-t)/2) • P (atom (A w)) →
      (D t ^ 2) (P (atom (A w))) ≠ 0

end Langlands.Endoscopy.CoTempered
