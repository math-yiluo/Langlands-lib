import Langlands.Endoscopy.CoTempered.StarHeadPlane
import Langlands.Endoscopy.CoTempered.StarFamilySegment
import Langlands.Endoscopy.CoTempered.StarSupportTable
import Langlands.Endoscopy.CoTempered.StarComponentInputs

/-! # Segment geometry for all the families in a bounded table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData
open scoped Classical
universe t v k i g r o a w u z b

namespace StarFamilyHeads

/-- Packet addition and identification of the interior at a line above
the split even group of rank zero. -/
def AtPlane {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] (D : TableJacquetData B E W)
    (M : TableLabels B W) {n : ℕ} (Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear n E))
    (ρ : W) (s : TableOcc B) : Prop :=
  ∃ (Z : JacquetTable B W) (U : InitialTower.System D), Z.L = M ∧
    D.ActualInduction ρ 1 (U.A ρ) ∧ (∃ y, InitialTableLine.Addition Z U ρ s y) ∧
    ∃ h : n = D.rank ρ,
      Nonempty ((h ▸ Q : SmoothRep.{0,u,max g r} ℂ (GeneralLinear (D.rank ρ) E)).representation.Equiv
        (D.seg ρ 1).representation)

/-- Models for the four segment rows, including the presentations of
pairs at the full and interior lengths. -/
def Models {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData) :
    letI := T.topology
    TableJacquetData B E.Carrier W → TableLabels B W → ℕ → TableOcc B → W → ℕ → Prop :=
  letI := T.topology
  fun D M N σ ρ d =>
    TableJacquetData.FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ d ∧
    (∃ (c : E.Carrier ≃+* E.Carrier) (hc : Continuous c) (hc' : Continuous c.symm),
      D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc')) ∧
    ∃ (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) E.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-1)) E.Carrier))
      (J : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) E.Carrier))),
    let rows := HeadRows.{t,v,k,i,g,r,o,w,u} T D ρ
    let induce := fun {n} => @bySegment.{t,v,k,i,g,max u r,o,w,u} _ _ _ _ B _ _ _ W D n
    let inside := J.elim (unchanged B) induce
    rows d d d S (induce X) (induce Y) ∧
    rows (d-1) (d-2) d X (unused B) inside ∧
    rows (d-1) d (d-2) Y inside (unused B) ∧
    J.elim (d = 2) (fun Q => d ≠ 2 ∧ rows (d-2) (d-2) (d-2) Q (unused B) (unused B)) ∧
    (∀ s : TableOcc B, InFamily σ s.key → s.key.G.degree + 2 * (D.rank ρ * d) ≤ N →
      Raises.{t,v,k,i,g,max u r,o,a,w,u} D M O S (Multiset.replicate 2 (ρ,d)) s N) ∧
    J.elim True (fun Q => ∀ s : TableOcc B, InFamily σ s.key →
      s.key.G.degree + 2 * (D.rank ρ * (d-2)) ≤ N →
      if s.key.G = Index.splitEven 0 ∧ D.rank ρ * (d-2) = 1 then
        AtPlane.{t,v,k,i,g,max u r,o,w,u} D M Q ρ s
      else Raises.{t,v,k,i,g,max u r,o,a,w,u} D M O Q (JacquetBlocks.added ρ d 2) s N) ∧
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param M).count (ρ,d) →
      ∃ p : B.Presentation s.key,
        StarHeadPacket.Presents.{t,v,k,i,g,max u r,o,a,w,u} D M O S (Multiset.replicate 2 (ρ,d)) p ∧
        ((s.param M).count (ρ,d) = 2 →
          letI := T.generalLinearLocallyCompactSpace (D.rank ρ * d)
          letI := T.generalLinearNonarchimedean (D.rank ρ * d)
          ∃ H', ∃ P : TableLevi B E.Carrier s.code.1 H' (D.rank ρ),
            D.levi s.code.1 (D.rank ρ) H' = some P ∧
            ∃ X : StarLinearSegment.Head.{u,max g r} T S (D.rank ρ),
              P.HeadCoordinates (D.seg ρ d) (O.model p) (O.linear.product p) S X.Action))

end StarFamilyHeads

/-- Use the early tempered step at the current degree and the induction
hypotheses below it to construct the geometry for every family. -/
def StarFamilyHeadsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    ∀ (C : Comparisons V), (L.componentClaims C).Below G → L.ComponentEarly C G →
    StarTablePairings R G →
    ∀ {Y : Type u} [Group Y] [TopologicalSpace Y]
      {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)},
    B.TensorCatalog π → PacketCoordinates B → B.OrdinaryDeterminants →
    ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
      {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : TableLabels B W),
    (∀ x : Key G.extension, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key G.extension, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M basis x e)) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B E.Carrier W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E.Carrier) → Prop),
    D.SegAttached T.toLocalFieldData attached → D.Tower → D.Signs →
    (∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries) →
    (∀ ρ, D.rank ρ = (basis ρ).1.val) →
    (∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
      2 ≤ d → (ρ,d) ∈ σ.param M → ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
      OrbitRow.{t,v,k,i,g,r,o,a,w,u,z,b} (R.transfer G.extension) D M G.degree jac C) →
    (∀ jac, D.Actual jac → ∀ code, ∀ (σ : TableOcc B) ρ d,
      2 ≤ d → Odd ((σ.param M).count (ρ,d)) →
      (tableSpectrum B M code jac).power ρ d σ ((σ.param M).count (ρ,d)) = 0 →
      StarFamilyHeads.Models.{t,v,k,i,g,r,o,a,w,u} (R.ops G.extension) T D M G.degree σ ρ d) →
    Nonempty (StarSegmentGeometry.{t,v,k,i,g,max g u r,o,w,u,max ((max g u r)+1) g v}
      (F := F) D G.degree M basis)

end Langlands.Endoscopy.CoTempered
