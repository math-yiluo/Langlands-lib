import Langlands.Endoscopy.CoTempered.PairOccurrence.MixedSelectionTable
import Langlands.Endoscopy.CoTempered.MixedPairTower
import Langlands.Endoscopy.CoTempered.MixedComponentTableAssembly

/-! # Bounded lines and marked summands with a full pair occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.PairOccurrence
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedEndpoint
open MixedTableScope StarPairColumn StarPairShortening Aubert.General GeneralLinear AubertLevi
open scoped Classical
universe t v k i g r o a w u s f l
set_option maxHeartbeats 6000000

/-- Within the same family, use any chain with the designated first block
for the tail. For the positive mark use the actual multiplicities on both
presentations and the permitted range of raising data. -/
def MixedPairLineStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B}
    (O : J.Operators) {W : Type w} [DecidableEq W] (T : JacquetTable B W)
    (σ : TableOcc B) (N : ℕ) {E : Type u} [Field E] [TopologicalSpace E]
    (D : TableJacquetData B E W) (A U Z I : Module.End ℕ (TableIrr B →₀ ℕ)),
  (∀ {ρ d} (R : MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O T σ N D ρ d A U Z I)
    {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ} (C : StarChain φ p) (τ : TableOcc B),
    C.ρ = ρ → C.d = d →
    -- A model is required only when the two-copy member occurs in the
    -- full pair column from the stripped member, computed here by A.
    (∀ Y : InitialBounded.Segment R.Ω.spectrum C.ρ C.d,
      Y.A = A → Y.B = I →
      PairOccurrence.MixedBounded.Models T D R.Ω C τ U Y) →
    (∀ e, d < e → e ≤ C.t → e % 2 = d % 2 →
      TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ e ∧
      ∀ v, T.jac ρ e (U v) = U (T.jac ρ e v)) →
    Nonempty (PairOccurrence.MixedSelectionTable.Segment T D R.Ω C τ U)) ∧
  ∀ {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
    {ok : StarPacketRange.{f,g,max g u r,i,o,t,v,k,a,l} O S}
    {c : StarPacketCase.{f,g,max g u r,i,o,w,t,v,k,a,l} O S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    (R : MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O T σ N D C.ρ C.d A U Z I)
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z : Key K} {p : B.Presentation x} {M : p.Counts}
    {q : B.Presentation y} {H : q.Counts} {h : B.Presentation z} {L : h.Counts}
    (act : MixedAction O p M q H h L (MixedShift.replacement c.X C dual hρ hg).blocks)
    (G : Index (Quadratic V)) (b₀ : MixedTable.Fiber T.L h.residual)
    (full : ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    full C.d = A → O.Realizes h L → O.Realizes q H →
    Multiplicities O (full c.X.D.b) h → Multiplicities O (full c.X.D.b) q →
    Within G q.residual.G → h.residual.G.degree + 2 * (D.rank C.ρ * c.X.D.b) ≤ N →
    (∀ e, C.d ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
      ∀ τ : TableOcc B, InFamily σ τ.key → τ.key.G.degree + 2 * (D.rank C.ρ * e) ≤ N →
        Raise O T.L (full e) (Multiset.replicate 2 (C.ρ,e)) τ N) →
    (∀ e, C.d < e → C.t ≤ e → e ≤ c.X.D.b → e % 2 = C.d % 2 →
      (∃ X Y, PairDerivative (T.jac C.ρ e) (full e) X Y (full (e-2))) ∧
      ∀ x y, 2 ∣ (T.jac C.ρ e ^ 2) (atom x) y) →
    (∀ e, C.d < e → C.t ≤ e → e % 2 = C.d % 2 → ∀ v,
      T.jac C.ρ e (U v) = U (T.jac C.ρ e v)) →
    (C.t = C.d → ∀ j (hmem : R.Ω.mem (b₀.occ j)),
      R.Y.weight ((b₀.occ j).param T.L + Multiset.replicate 2 (C.ρ,C.d)) ≤ R.Y.cap →
      Nonempty (MixedComponentEndpointRow.Data T R.Ω C.ρ C.d R.Y ⟨b₀.occ j,hmem⟩
        ⟨(B.P q.residual).group,act.F.quotient j⟩)) →
    C.d ≤ c.X.D.b → Nonempty (MixedComponentTableAssembly.Line act T R.Ω G U b₀)

#check MixedPairLineStatement
end Langlands.Endoscopy.CoTempered.PairOccurrence
