import Langlands.Endoscopy.CoTempered.StarPairShortening
import Langlands.Endoscopy.CoTempered.MixedSelectionTable

/-! # The specified pair and its shortened columns in a mixed family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Finsupp
open StarPairColumn JacquetBlocks StarPairShortening MixedEndpoint
open scoped Classical
universe t v k i g r o a w
set_option maxHeartbeats 2800000

/-- Keep the particular four operators and the degree bound for the mixed
segment. The ordinary bounded segment provides the first derivative at
two copies and the cuspidal law. The other columns use the specified
presentations, including the plane and empty shortened insertions. -/
def MixedPairSegmentStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V)), L.PacketInput G →
    let B := L.table K
    let O := L.ops K
    ∀ {W : Type w} [DecidableEq W] (T : JacquetTable B W) (σ : TableOcc B),
    σ.key.G.SameFamily G → ∀ Ω : MixedTail.Scope T.spectrum,
    (∀ x, Ω.mem x ↔ InFamily σ x.key) →
    ∀ rank : W → ℕ, (∀ s : TableOcc B, dim rank (s.param T.L) = s.key.G.degree) →
    (∀ s : TableOcc B, s.key.G.degree ≤ G.degree) →
    (∀ (F : Module.End ℕ (TableIrr B →₀ ℕ)) (extra : Multiset (W × ℕ)),
      (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + dim rank extra ≤ G.degree →
        Raise O T.L F extra s G.degree) →
      InitialBounded.Within Ω.spectrum F extra (weight rank) G.degree) ∧
    ∀ (ρ : W) (d : ℕ) (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
    Nonempty (InitialBounded.Segment (starFamilySpectrum T.L T.code T.jac σ) ρ d) →
    PairDerivative (T.jac ρ d) A U Z I → (∀ q, I (atom q) ≠ 0) →
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (rank ρ * d) ≤ G.degree →
      Raise O T.L A (Multiset.replicate 2 (ρ,d)) s G.degree) →
    Short O T.L σ rank I ρ d G.degree →
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param T.L).count (ρ,d) →
      ∃ p : B.Presentation s.key, Nonempty (Data O T.L A (Multiset.replicate 2 (ρ,d)) p)) →
    ∃ Y : InitialBounded.Segment Ω.spectrum ρ d,
      Y.A = A ∧ Y.L = U ∧ Y.R = Z ∧ Y.B = I ∧ Y.weight = weight rank ∧ Y.cap = G.degree ∧
      ∀ b, Y.weight (Ω.spectrum.param b + added ρ d 2) ≤ Y.cap →
        ∀ z, Y.B (atom (Ω.spectrum.code b)) z ≤ 1

#check MixedPairSegmentStatement
end Langlands.Endoscopy.CoTempered
