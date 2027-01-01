import Langlands.Endoscopy.CoTempered.StarPairShortening
import Langlands.Endoscopy.CoTempered.MixedSelectionTable

/-! # Specified Jacquet columns at a common degree bound -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Finsupp
open StarPairColumn JacquetBlocks StarPairShortening MixedEndpoint
open scoped Classical
universe t v k i g r o a w
set_option maxHeartbeats 2800000

/-- Use compatibility at the target of each presentation. The numerical
cap may be the degree of a group in a different family. The first
Jacquet and cuspidal laws come from the ordinary bounded segment. -/
def MixedFamilySegmentStatement : Prop :=
  StarPairMultiplicityStatement.{t,v,k,i,g,r,o,a,w} →
  StarPairColumnStatement.{t,v,k,i,g,r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (O : J.Operators) (N : ℕ),
    (∀ x : Key K, x.G.Tempered x.ψ → x.G.degree ≤ N → O.Compatible x) →
    ∀ {W : Type w} [DecidableEq W] (T : JacquetTable B W) (σ : TableOcc B)
      (Ω : MixedTail.Scope T.spectrum),
    (∀ x, Ω.mem x ↔ InFamily σ x.key) →
    ∀ rank : W → ℕ, (∀ s : TableOcc B, dim rank (s.param T.L) = s.key.G.degree) →
    (∀ s : TableOcc B, s.key.G.degree ≤ N) →
    (∀ (F : Module.End ℕ (TableIrr B →₀ ℕ)) (extra : Multiset (W × ℕ)),
      (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + dim rank extra ≤ N →
        Raise O T.L F extra s N) →
      InitialBounded.Within Ω.spectrum F extra (weight rank) N) ∧
    ∀ (ρ : W) (d : ℕ) (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
    Nonempty (InitialBounded.Segment (starFamilySpectrum T.L T.code T.jac σ) ρ d) →
    PairDerivative (T.jac ρ d) A U Z I → (∀ q, I (atom q) ≠ 0) →
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (rank ρ * d) ≤ N →
      Raise O T.L A (Multiset.replicate 2 (ρ,d)) s N) →
    Short O T.L σ rank I ρ d N →
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param T.L).count (ρ,d) →
      ∃ p : B.Presentation s.key, Nonempty (Data O T.L A (Multiset.replicate 2 (ρ,d)) p)) →
    ∃ Y : InitialBounded.Segment Ω.spectrum ρ d,
      Y.A = A ∧ Y.L = U ∧ Y.R = Z ∧ Y.B = I ∧ Y.weight = weight rank ∧ Y.cap = N ∧
      ∀ b, Y.weight (Ω.spectrum.param b + added ρ d 2) ≤ Y.cap →
        ∀ z, Y.B (atom (Ω.spectrum.code b)) z ≤ 1

#check MixedFamilySegmentStatement
end Langlands.Endoscopy.CoTempered
