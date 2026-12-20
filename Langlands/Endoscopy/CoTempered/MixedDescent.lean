import Langlands.Endoscopy.CoTempered.MixedGap
import Langlands.Endoscopy.CoTempered.MixedOccurrence

/-! # The lower chain in the mixed case at or above the top length -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.MoeglinWaldspurger MixedPoints MixedEndpoint MixedOccurrence
open scoped Classical
universe u v w j a i o r

namespace MixedDescent

/-- The positive Jacquet data on the mixed line. The centered induction by a
segment of length `e` acts by `G e`, and `L` adjoins the fixed mixed segment.
Only coincident endpoints require the additional standard module calculation. -/
structure Data {W : Type w} (X : JacquetSpectrum.{w,j,a} W) (b : W) (n d t : ℕ)
    (G Q : ℕ → Module.End ℕ (X.U →₀ ℕ)) (L : Module.End ℕ (X.U →₀ ℕ))
    (σ τ : X.Rep) (T η : X.U) : Prop where
  base : L (atom (X.code σ)) T ≠ 0
  induced : G n (atom (X.code σ)) (X.code τ) ≠ 0
  head : L (atom (X.code τ)) η ≠ 0
  member : G n (atom T) η ≠ 0
  param : ∀ e, d ≤ e → e ≤ n → e % 2 = d % 2 → ∀ π,
    G e (atom (X.code σ)) (X.code π) ≠ 0 → X.param π = X.param σ + Multiset.replicate 2 (b,e)
  top : ∀ e, d ≤ e → e ≤ n → e % 2 = d % 2 → ∀ π, (b,e) ∈ X.param π →
    Nonempty (X.Top.{w,j,a,i,o,r} π b e)
  absent : ∀ e, t ≤ e → e % 2 = d % 2 → (b,e) ∉ X.param σ
  bound : ∀ e, t ≤ e → e % 2 = d % 2 → X.power b e σ ((X.param σ).count (b,e) + 1) = 0
  pair : ∀ e, d < e → t ≤ e → e ≤ n → e % 2 = d % 2 →
    ∃ U V, ECR.PairDerivative (X.jac b e) (G e) U V (G (e-2))
  divided : ∀ e, d < e → t ≤ e → e ≤ n → e % 2 = d % 2 → ∀ v,
    (X.jac b e ^ 2) v = 2 • Q e v
  commute : ∀ e, d < e → t ≤ e → e % 2 = d % 2 → ∀ v, X.jac b e (L v) = L (X.jac b e v)
  endpoint : t = d → ∃ R B temp v,
    Nonempty (Row (X.jac b d) (G d) L R B temp (X.code σ) T v)

end MixedDescent

/-- For the added GL length `n ≥ t`, the marked tempered constituent has
the endpoint of Lemma 7.6.2 when `t = d`, and descends to `t-2` otherwise. -/
def MixedDescentStatement : Prop :=
  MixedPointsStatement.{u,v} → HNTRunsStatement.{u,v} → MixedOccurrenceStatement.{u,v,a} →
  MixedGapStatement.{w,j,a,i,o,r} → MixedEndpointStatement.{w,j,a} →
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : F.TopologicalData)
    (ρ : K.CuspidalDatum.{max u v,u}) (x : ℝ) {W : Type w}
    (X : JacquetSpectrum.{w,j,a} W) (b : W) (n d t : ℕ)
    (G Q : ℕ → Module.End ℕ (X.U →₀ ℕ)) (L : Module.End ℕ (X.U →₀ ℕ))
    (σ τ : X.Rep) (N : ℕ → Module.End ℕ (X.U →₀ ℕ)) (A : Equiv.Perm X.U)
    (H : Negative.{u,v,a} F K ρ x N (fun e => t ≤ e))
    (J : Multisegment) (c : ℤ) (z w' : X.U),
    2 ≤ d → d ≤ t → t ≤ n → t % 2 = d % 2 → n % 2 = t % 2 →
    2 * (x + (c : ℝ)) + (n : ℝ) = 1 →
    H.rel J z → H.rel (J + doubled c (n/2)) w' →
    (∀ e, t ≤ e → ECR.AubertDerivative A (N e) (X.jac b e)) →
    MixedDescent.Data.{w,j,a,i,o,r} X b n d t G Q L σ τ (A z) (A w') →
    X.param τ = X.param σ + Multiset.replicate 2 (b,n) ∧
    (t = d → ∃ τ', X.system.chain b n ((n-d)/2) τ = some τ' ∧ X.system.deriv b d τ' = none) ∧
    (d < t → X.system.chain b n ((n-(t-2))/2) τ ≠ none)

end Langlands.Endoscopy.CoTempered
