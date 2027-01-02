import Langlands.Endoscopy.CoTempered.MixedFamilySegment
import Langlands.Endoscopy.CoTempered.MixedPairTower
import Langlands.Endoscopy.CoTempered.StarFamilyRows
import Langlands.Endoscopy.CoTempered.StarCases

/-! # The actual segment operators of a chain on a degree-cut row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData
open scoped Classical
open StarPairShortening MixedEndpoint JacquetBlocks
universe t v k i g r o a w u s
set_option maxHeartbeats 6500000
namespace MixedFamilyTower

/-- The component system, the head calculations, and packet multiplicities. -/
structure Lemmas : Prop where
  system : MixedTableSystemStatement.{u,g,max g u r,i,o,w,t,v,k,a,u,s}
  scope : MixedTableScopeStatement.{u,g,max g u r,i,o,w,t,v,k,u}
  sep : TableSeparationStatement.{u,g,max g u r,i,o,w,t,v,k}
  support : StarSupportDerivativeStatement.{t,v,k,i,g,r,o,w,u}
  head : StarHeadPairStatement.{t,v,k,i,g,r,o,w,u}
  plane : StarHeadPlaneStatement.{t,v,k,i,g,max u r,o,w,u}
  counts : StarPresentationCountsStatement.{t,v,k,i,g,max u r,o,a,w,u}
end MixedFamilyTower

/-- Retain the three nonempty models and the optional interior from the
head rows. The ordinary bounded segment is used only at the bottom of the
chain. All higher lengths on the chain get their own finite induction law. -/
def MixedFamilyTowerStatement : Prop :=
  MixedFamilyTower.Lemmas.{t,v,k,i,g,r,o,a,w,u,s} →
  MixedFamilySegmentStatement.{t,v,k,i,g,max g u r,o,a,w} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g u r,o,a,w} →
  StarPairColumnStatement.{t,v,k,i,g,max g u r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    let O := R.ops G.extension
    ∀ (C₀ : Comparisons V), (L.componentClaims C₀).Below G → L.ComponentEarly C₀ G →
    StarTablePairings R G →
    (∀ x : Key G.extension, (B.group x).AbelianIndexTwo → x.G.degree ≤ 2) →
    ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
      {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : JacquetTable B W),
    BlockTraceCatalog B → (∀ x : Key G.extension, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key G.extension, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M.L basis x e)) →
    (∀ ξ, TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g u r,o,w,s} M.L ξ M.jac) →
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B E.Carrier W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E.Carrier) → Prop),
    D.SegAttached T.toLocalFieldData attached → D.Tower →
    (∀ ρ, D.rank ρ = (basis ρ).1.val) →
    D.Actual M.jac → ∀ (σ : TableOcc B) {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
      (C : StarChain φ p), σ.param M.L = φ →
    let ρ := C.ρ
    let d := C.d
    Nonempty (InitialBounded.Segment (M.familySpectrum σ) ρ d) →
    (∀ e, 2 ≤ e → (ρ,e) ∈ σ.param M.L →
      StarFamilyHeads.Models.{t,v,k,i,g,r,o,a,w,u} O T D M.L G.degree σ ρ e) →
    (∀ e, d ≤ e → e ≤ C.t → e % 2 = d % 2 →
      FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ e) ∧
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
    (∀ b : TableOcc B, InFamily σ b.key → b.key.G.degree + 2 * (D.rank ρ * d) ≤ G.degree →
      ∃ x, ∃ P : B.Presentation x, P.residual = b.key ∧ x.G.degree ≤ G.degree ∧ O.Compatible x ∧
        StarHeadPacket.Presents.{t,v,k,i,g,max u r,o,a,w,u} D M.L O S (Multiset.replicate 2 (ρ,d)) P) ∧
    ∃ A U Z I, InducedColumns.{t,v,k,i,g,max u r,o,w,u} D S A ∧
      InducedColumns.{t,v,k,i,g,max u r,o,w,u} D X U ∧
      InducedColumns.{t,v,k,i,g,max u r,o,w,u} D Y Z ∧
      J.elim (I = LinearMap.id) (fun Q => InducedColumns.{t,v,k,i,g,max u r,o,w,u} D Q I) ∧
      PairSeries.{t,v,k,i,g,max u r,o,w,u} D ρ d A U Z I ∧
      ∃ H : MixedPairTower.Result.{t,v,k,i,g,r,o,a,w,u,s} O M σ G.degree D ρ d A U Z I,
        H.Ω.mem σ

#check MixedFamilyTowerStatement
end Langlands.Endoscopy.CoTempered
