import Langlands.Endoscopy.CoTempered.StarPairPacket

/-! # The segment comparison with a common degree bound across families -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Aubert.General GeneralLinear AubertLevi
open StarPairColumn StarPairShortening
open scoped Classical
universe t v k i g r o a w u

/-- The family of the occurrence can differ from the family used to fix
the global cap. Only packet inputs in the family being compared are used. -/
def StarFamilySegmentStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (R : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (N : ℕ),
    let B := R.table K
    let O := R.ops K
    ∀ {W : Type w} [DecidableEq W] (M : TableLabels B W),
    ∀ {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → 0 < D.rank ρ → 2 ≤ d → D.Tower →
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d →
    D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (code : Function.Injective (TableOcc.code (B := B))) (σ : TableOcc B),
    (∀ H : Index (Quadratic V), σ.key.G.SameFamily H → H.degree ≤ N → R.PacketInput H) →
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree ≤ N) →
    (∀ s : TableOcc B, JacquetBlocks.dim D.rank (s.param M) = s.key.G.degree) →
    ∀ (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
    PairDerivative (jac ρ d) A U Z I → (∀ q, I (Finsupp.single q 1) ≠ 0) →
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (D.rank ρ * d) ≤ N →
      Raise O M A (Multiset.replicate 2 (ρ,d)) s N) →
    Short O M σ D.rank I ρ d N →
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param M).count (ρ,d) → D.PairTarget O M A ρ d s) →
    Nonempty (InitialBounded.Segment (starFamilySpectrum M code jac σ) ρ d)

end Langlands.Endoscopy.CoTempered
