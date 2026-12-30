import Langlands.Endoscopy.CoTempered.StarFamilyTop
import Langlands.Endoscopy.CoTempered.StarFamilyGeometry
import Langlands.Endoscopy.CoTempered.StarFamilyPlane
import Langlands.Endoscopy.CoTempered.InitialPairPackets

/-! # Family geometry from orbit positions and presentation comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi MixedProductTensor
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData StarLinearSegment
open PadicField.TopologicalData
open scoped Classical
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open StarFamilyPositions
universe t v k i g r o a w u z b
set_option maxHeartbeats 3000000

namespace StarFamilyAssembly

/-- Compare the full and interior heads with the ordinary presentations.
The split plane is handled separately by the principal torus tests. -/
def Linear {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData) :
    letI := T.topology
    ∀ (_D : TableJacquetData B F.Carrier W), TableLabels B W → TableOcc B → W → ℕ →
    (W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop) → Prop :=
  letI := T.topology
  fun D M σ ρ d attached =>
    (∀ (h : 0 < D.rank ρ) (A : SupercuspidalRep.{u,max g u r} (F := F.Carrier) (n := D.rank ρ)),
      attached ρ (D.rank ρ) A.obj →
      let b := line T h A
      (∀ hd : 0 < d,
        let Δ := centered b d hd
        ∀ S : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * d) F.Carrier),
        Realizes T Δ S → ∀ j, M.label σ.key j = (ρ,d) →
        let c := (B.P σ.key).block j
        InitialPairRows.Charts.{t,v,k,i,g,max u r,o,a,w,u} D O S c ∧
        ∀ x s : TableOcc B, InFamily σ s.key → InitialPairKeys.Pair c x s →
          (s.param M).count (ρ,d) = 2 → ∀ p : B.Presentation s.key,
          p.residual = x.key → p.t = 1 → (∀ i, p.gl i = c) →
            letI := T.generalLinearLocallyCompactSpace (D.rank ρ * d)
            letI := T.generalLinearNonarchimedean (D.rank ρ * d)
            ∃ H', ∃ P : TableLevi B F.Carrier s.code.1 H' (D.rank ρ),
              D.levi s.code.1 (D.rank ρ) H' = some P ∧
              P.HeadCoordinates (D.seg ρ d) (O.model p) (O.linear.product p) S
                (LastTensor Δ (n := D.rank ρ * d) (D.seg ρ d))) ∧
      ∀ (hd : 0 < d-2) (Q : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear (D.rank ρ * (d-2)) F.Carrier)),
        Realizes T (centered b (d-2) hd) Q → ∀ y : Key K, InFamily σ y →
        y.G.Tempered y.ψ → (B.P y).bad = 0 → ∀ j, M.label y j = (ρ,d-2) →
          InitialPairRows.Charts.{t,v,k,i,g,max u r,o,a,w,u} D O Q ((B.P y).block j))

/-- One common set of used labels for the segment rows and the recursive
splittings, with a single automorphism of the coefficient field. -/
def Rows {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData) :
    letI := T.topology
    TableJacquetData B F.Carrier W → TableLabels B W → ℕ →
    (W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop) → Prop :=
  letI := T.topology
  fun D M N attached => ∃ (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm)
      (use : W → Prop),
    let a := fun ρ => dualAction (D.rank ρ) c hc hc'
    (∀ ρ, use ρ → StarFamilyGeometry.Rank.{t,v,k,i,g,max u r,o,w,u} T D ρ (a ρ)) ∧
    (∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
      2 ≤ d → (ρ,d) ∈ σ.param M → ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
      StarFamilyGeometry.Transfer.{t,v,k,i,g,max g u r,o,a,w,z,b} U M N jac use C) ∧
    ∀ (σ : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → (ρ,d) ∈ σ.param M →
      use ρ ∧
      (∀ X, attached ρ (D.rank ρ) X → attached ρ (D.rank ρ) (SmoothRep.pullback (a ρ) X)) ∧
      (∀ l, 1 < l → d-2 ≤ l → l ≤ d →
        StarSegmentRows.Positions.{t,v,k,i,g,max u r,o,w,u} T D ρ l (a ρ)) ∧
      Linear.{t,v,k,i,g,r,o,a,w,u} O T D M σ ρ d attached ∧
      (D.rank ρ = 1 → d = 3 → InitialPairPackets.Binary.{t,v,k,i,g,max u r,o,a,w,u} U D M ρ)

end StarFamilyAssembly

/-- Derive the transfer rows and Levi models, including the split-plane
packet comparison, without assuming an existing table of top derivatives. -/
def StarFamilyAssemblyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    L.ComponentTemperedInput G → StarSpectral.InRange (L.transfer G.extension) G.degree →
    StarTablePairings R G → BlockTraceCatalog B → B.TrivialEndpoint →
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
    D.SegAttached T.toLocalFieldData attached → D.AttachedRank attached → D.Tower → D.Signs →
    (∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries) →
    (∀ ρ, D.rank ρ = (basis ρ).1.val) →
    StarFamilyAssembly.Rows.{t,v,k,i,g,r,o,a,w,u,z,b} (R.ops G.extension) T D M G.degree attached →
    (∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
      2 ≤ d → (ρ,d) ∈ σ.param M → ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
      OrbitRow.{t,v,k,i,g,r,o,a,w,u,z,b} (R.transfer G.extension) D M G.degree jac C) ∧
    ∀ (σ : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → (ρ,d) ∈ σ.param M →
      StarFamilyLevi.Models.{t,v,k,i,g,max u r,o,a,w,u} (R.ops G.extension) T D M G.degree σ ρ d

end Langlands.Endoscopy.CoTempered
