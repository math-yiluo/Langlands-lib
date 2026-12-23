import Langlands.Endoscopy.CoTempered.StarJacquetCut
import Langlands.Endoscopy.CoTempered.StarJacquetTwist
import Langlands.Endoscopy.CoTempered.StarPacketPower
import Langlands.Endoscopy.CoTempered.StarJacquetTable
import Langlands.Endoscopy.Classification.GeneralStep
import Langlands.Endoscopy.ECR.JacquetDiagram

/-! # Jacquet tables from transfer diagrams on packet members -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Packet.BlockProjection
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe t v k i g r o a w u z

/-- The construction and comparison results for the Jacquet table. -/
structure StarPowerLemmas : Prop where
  operators : StarJacquetActionStatement.{t,v,k,i,g,r,o,w,u}
  cut : StarJacquetCutStatement.{t,v,k,i,g,r,o,w,u,u}
  twist : StarJacquetTwistStatement.{t,v,k,i,g,r,o,w,u}
  power : StarPacketPowerStatement.{t,v,k,i,g,r,o,w,u}
  spectral : StarSpectralStatement.{t,v,k,i,g,r,o,a}
  independence : LocalIndependenceStatement.{t,v,k,i,g,r,o}

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] {F : StarFactors.{u}}

/-- Data on actual parabolics and on the two sides of endoscopic transfer.
The family of stable scalars may depend on the cut. -/
structure StarPowerGeometry (D : TableJacquetData B E W) (N : ℕ)
    (L : TableLabels B W) (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) where
  tower : D.Tower
  finite : ∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries
  nonzero : ∀ ρ d, Nontrivial (D.seg ρ d)
  rank : ∀ ρ, D.rank ρ = (basis ρ).1.val
  signs : D.Signs
  regular : ∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ →
    B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular
  action : ∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ → B.EvenAction x
  lower : ∀ σ : TableOcc B, ∀ ρ d, 2 ≤ d → (ρ,d) ∈ σ.param L →
    ∃ y : Key K, y.G.Tempered y.ψ ∧ (B.P y).bad = 0 ∧ σ.key.G.SameFamily y.G ∧
      Finset.univ.val.map (L.label y) = lowerBlocks ρ d (σ.param L)
  diagrams : ∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
    2 ≤ d → (ρ,d) ∈ σ.param L → ∀ C : TableShortening L σ ρ d, σ.key.G.SameFamily C.key.G →
    ∃ Z : Set (Spectrum.ScalarDatum.{t,v,k,i,g,max g (r+1),o} B.S),
      Spectrum.ScalarDatum.Recursion Z ∧ ∀ x, ∃ n ∈ Z, ∃ m ∈ Z,
        Nonempty (Spectrum.JacquetDiagram.{t,v,k,i,g,max g (r+1),o,z,i} B.S
          (B.packet σ.key) (B.packet C.key) (C.matrix jac)
          (Finset.univ.filter fun j => C.row.label j = (ρ,d)) x (project C.row.f x) n m)
  restrictions : ∀ jac, D.Actual jac → ∀ code, StarTableRestrictions (tableSpectrum B L code jac)

/-- Construct a table of actual multiplicities, with full and previous
powers, on the restriction to the ambient degree. -/
def StarPowerTableStatement : Prop :=
  StarPowerLemmas.{t,v,k,i,g,r,o,a,w,u} →
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (G : Index (Quadratic V)) (K : Option (Quadratic V)),
    L.TemperedInput G → StarTablePairings L G → StarSpectral.InRange (L.transfer K) G.degree →
    let B := (StarBounded.cut G.degree L).table K
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {W : Type w} [DecidableEq W]
      {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : TableLabels B W)
      (D : TableJacquetData B E W), BlockTraceCatalog B →
    (∀ x : Key K, x.G.Tempered x.ψ → ∃ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M basis x e)) →
    StarPowerGeometry.{t,v,k,i,g,r,o,w,u,z} (F := F) D G.degree M basis →
    ∃ T : JacquetTable B W, T.L = M ∧ D.Actual T.jac ∧ T.Previous

end Langlands.Endoscopy.CoTempered
