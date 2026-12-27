import Langlands.Endoscopy.CoTempered.StarPairShortening
import Langlands.Endoscopy.CoTempered.StarPairEndpoint
import Langlands.Endoscopy.CoTempered.StarBounded
import Langlands.Endoscopy.CoTempered.StarJacquetCut

/-! # Equal pairs within the range of the tempered packet hypothesis -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Aubert.General GeneralLinear AubertLevi
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open StarPairColumn StarPairShortening
open scoped Classical
universe t v k i g r o a w u

/-- The full paired induction at a target, with a projection on its linear
data at count two. -/
def TableJacquetData.PairTarget {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {E : Type u} [Field E] [TopologicalSpace E]
    (D : TableJacquetData B E W) (O : J.Operators) (M : TableLabels B W)
    (A : Module.End ℕ (TableIrr B →₀ ℕ)) (ρ : W) (d : ℕ) (s : TableOcc B) : Prop :=
  ∃ p : B.Presentation s.key, Nonempty (StarPairShortening.Data O M A (Multiset.replicate 2 (ρ,d)) p) ∧
    ((s.param M).count (ρ,d) = 2 →
      ∃ H', ∃ P : TableLevi B E s.code.1 H' (D.rank ρ), D.levi s.code.1 (D.rank ρ) H' = some P ∧
        P.LinearProjection (D.seg ρ d) (O.model p) (O.linear.product p))

/-- On the bounded system construct the one-pair comparison from the
packet hypothesis, presentation data, support geometry and operator laws. -/
def StarPairPacketStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    let O := R.ops G.extension
    R.PacketInput G →
    ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
      {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : TableLabels B W),
    (∀ x : Key G.extension, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key G.extension, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M basis x e)) →
    ∀ {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → (∀ b, D.rank b = (basis b).1.val) → 2 ≤ d → D.Tower →
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d →
    D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (code : Function.Injective (TableOcc.code (B := B))) (σ : TableOcc B), σ.key.G.SameFamily G →
    ∀ (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
    PairDerivative (jac ρ d) A U Z I → (∀ q, I (Finsupp.single q 1) ≠ 0) →
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (D.rank ρ * d) ≤ G.degree →
      Raise O M A (Multiset.replicate 2 (ρ,d)) s G.degree) →
    Short O M σ D.rank I ρ d G.degree →
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param M).count (ρ,d) → D.PairTarget O M A ρ d s) →
    Nonempty (InitialBounded.Segment (starFamilySpectrum M code jac σ) ρ d)

end Langlands.Endoscopy.CoTempered
