import Langlands.Endoscopy.CoTempered.StarHeadPair
import Langlands.Endoscopy.CoTempered.StarHeadProjection
import Langlands.Endoscopy.CoTempered.StarPairPacket
import Langlands.Endoscopy.CoTempered.StarPresentationCounts

/-! # The bounded pair comparison from GL heads and presentation models -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Aubert.General GeneralLinear AubertLevi
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open StarPairColumn StarPairShortening
open scoped Classical
universe t v k i g r o a w u

namespace StarHeadPacket
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w}
    {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {E : Type u} [Field E] [TopologicalSpace E] {n : ℕ}
    (D : TableJacquetData B E W) (M : TableLabels B W)

/-- A good source and target with the given block insertion, at a listed
Levi whose inducing data agree with the presentation up to conjugation. -/
def Presents (O : J.Operators) (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (extra : Multiset (W × ℕ)) {x : Key K} (p : B.Presentation x) : Prop :=
  Nonempty (MixedTable.Fiber M p.residual) ∧ Nonempty (MixedTable.Fiber M x) ∧
  (∀ j, M.label x (p.keep j) = M.label p.residual j) ∧
  Finset.univ.val.map (fun z => M.label x (p.places (.inr z))) = extra ∧
  ∃ L, D.levi (B.P x).group n (B.P p.residual).group = some L ∧ Models O p L S

/-- Availability on the source side within the degree bound. -/
def Raises (O : J.Operators) (S : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (extra : Multiset (W × ℕ)) (s : TableOcc B) (bound : ℕ) : Prop :=
  ∃ x, ∃ p : B.Presentation x, p.residual = s.key ∧ x.G.degree ≤ bound ∧ Presents D M O S extra p

/-- At the split plane compare the sum of actual constituent vectors to
its unweighted packet. -/
def PlaneSum (Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E)) (ρ : W) (s : TableOcc B) : Prop :=
  ∃ y : TableOcc B, y.key.G = Index.splitEven 1 ∧ y.param M = Multiset.replicate 2 (ρ,1) ∧
    ∃ L, D.levi y.code.1 n s.code.1 = some L ∧
      ∃ v : (B.packet s.key).Occ → TableIrr B →₀ ℕ,
        (∀ j, StarConstituents (L.induced Q ({s with occ := j} : TableOcc B).code.2) (v j)) ∧
        ∑ j, v j = ∑ j : (B.packet y.key).Occ, Finsupp.single ({y with occ := j} : TableOcc B).code 1

end StarHeadPacket
open StarHeadPacket StarHeadPair TableJacquetData

/-- The segment needed at a vanishing odd power, using presentation
models and the geometric data at the four possible segment rows. -/
def StarHeadPacketStatement : Prop :=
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
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B E.Carrier W) (ρ : W) (d : ℕ)
      (c : E.Carrier ≃+* E.Carrier) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E.Carrier) → Prop),
    D.SegAttached T.toLocalFieldData attached → (∀ b, D.rank b = (basis b).1.val) → 2 ≤ d → D.Tower →
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d →
    D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (code : Function.Injective (TableOcc.code (B := B))) (σ : TableOcc B), σ.key.G.SameFamily G →
    ∀ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) E.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-1)) E.Carrier))
      (J : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) E.Carrier))),
    let rows := HeadRows.{t,v,k,i,g,r,o,w,u} T D ρ
    let induce := fun {n} => @bySegment.{t,v,k,i,g,max u r,o,w,u} _ _ _ _ B _ _ _ W D n
    let inside := J.elim (unchanged B) induce
    rows d d d S (induce X) (induce Y) →
    rows (d-1) (d-2) d X (unused B) inside →
    rows (d-1) d (d-2) Y inside (unused B) →
    J.elim (d = 2) (fun Q => d ≠ 2 ∧ rows (d-2) (d-2) (d-2) Q (unused B) (unused B)) →
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (D.rank ρ * d) ≤ G.degree →
      Raises.{t,v,k,i,g,max u r,o,a,w,u} D M O S (Multiset.replicate 2 (ρ,d)) s G.degree) →
    J.elim True (fun Q => ∀ s : TableOcc B, InFamily σ s.key →
      s.key.G.degree + 2 * (D.rank ρ * (d-2)) ≤ G.degree →
      if s.key.G = Index.splitEven 0 ∧ D.rank ρ * (d-2) = 1 then
        PlaneSum.{t,v,k,i,g,max u r,o,w,u} D M Q ρ s
      else Raises.{t,v,k,i,g,max u r,o,a,w,u} D M O Q (JacquetBlocks.added ρ d 2) s G.degree) →
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param M).count (ρ,d) →
      ∃ p : B.Presentation s.key,
        Presents.{t,v,k,i,g,max u r,o,a,w,u} D M O S (Multiset.replicate 2 (ρ,d)) p ∧
        ((s.param M).count (ρ,d) = 2 →
          letI := T.generalLinearLocallyCompactSpace (D.rank ρ * d)
          letI := T.generalLinearNonarchimedean (D.rank ρ * d)
          ∃ H', ∃ P : TableLevi B E.Carrier s.code.1 H' (D.rank ρ),
            D.levi s.code.1 (D.rank ρ) H' = some P ∧
            ∃ X : StarLinearSegment.Head.{u,max g r} T S (D.rank ρ),
              P.HeadCoordinates (D.seg ρ d) (O.model p) (O.linear.product p) S X.Action)) →
    Nonempty (InitialBounded.Segment (starFamilySpectrum M code jac σ) ρ d)

end Langlands.Endoscopy.CoTempered
