import Langlands.Endoscopy.CoTempered.MixedFamilyTower
import Langlands.Endoscopy.CoTempered.StarFamilyGeometry
import Langlands.Endoscopy.CoTempered.StarSegmentPair

/-! # The bounded component tower with specified segment cuts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData
open scoped Classical
open StarPairShortening MixedEndpoint JacquetBlocks
universe t v k i g r o a w u s
open StarLinearSegment PadicField.TopologicalData
set_option maxHeartbeats 7200000
set_option maxRecDepth 4800

/-- Keep a single attached class, the cuts and the presentation data for
its heads together, including the exceptional split plane. -/
def MixedCutTowerStatement : Prop :=
  StarSegmentRankStatement.{t,v,k,i,g,max u r,o,w,u} →
  StarSegmentPairStatement.{t,v,k,i,g,r,o,w,u} →
  InitialPairNamesStatement.{t,v,k,i,g,max g u r,o,w,u} →
  InitialPairRowsStatement.{t,v,k,i,g,max u r,o,u,a,w,u} →
  MixedFamilyTower.Lemmas.{t,v,k,i,g,max u r,o,a,w,u,s} →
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
    StandardRange B → ∀ {Y₀ : Type u} [Group Y₀] [TopologicalSpace Y₀]
      {π : ∀ b, ARep nonarchimedean Y₀ (B.C.dim b)},
    B.TensorCatalog π → PacketCoordinates B → B.OrdinaryDeterminants →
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
    ∀ (c : E.Carrier ≃+* E.Carrier) (hc : Continuous c) (hc' : Continuous c.symm)
      (rk : D.AttachedRank attached),
    let a₀ := dualAction (D.rank ρ) c hc hc'
    (∀ X, attached ρ (D.rank ρ) X → attached ρ (D.rank ρ) (SmoothRep.pullback a₀ X)) →
    StarFamilyGeometry.Rank.{t,v,k,i,g,max u r,o,w,u} T D ρ a₀ →
    (∀ l, 1 < l → d-2 ≤ l → l ≤ d →
      StarSegmentRows.Positions.{t,v,k,i,g,max u r,o,w,u} T D ρ l a₀) →
    StarFamilyPositions.Presentations.{t,v,k,i,g,r,o,a,w,u} O T D M.L G.degree σ ρ d attached →
    (∀ e, FiniteInduction.{t,v,k,i,g,max u r,o,w,u} D ρ e) ∧ D.SupportGeometry ρ a₀ ∧
    ∃ (P₀ : SupercuspidalRep.{u,max g u r} (F := E.Carrier) (n := D.rank ρ))
      (S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) E.Carrier))
      (X Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-1)) E.Carrier))
      (J : Option (SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) E.Carrier))),
    attached ρ (D.rank ρ) P₀.obj ∧
    Cuts (line T (rk.pos ρ) P₀) d C.hd a₀ (D.seg ρ d) (D.seg ρ (d-2)) S X Y J ∧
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

#check MixedCutTowerStatement
end Langlands.Endoscopy.CoTempered
