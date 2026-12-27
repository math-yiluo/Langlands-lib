import Langlands.Endoscopy.CoTempered.StarSupportRow
import Langlands.Endoscopy.CoTempered.StarLowerBlocks
import Langlands.Endoscopy.CoTempered.StarPowerApplication

/-! # Constructing the bounded segment geometry from support and transfer data -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow
open scoped Classical
universe t v k i g r o a w u z b

/-- For the cut system construct the comparison geometry used in the power
calculation. The one-pair condition is only needed for vanishing odd powers. -/
def StarSupportTableStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    R.ComponentTemperedInput G → StarTablePairings R G →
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
    ∀ {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ (D : TableJacquetData B E W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → D.Tower → D.Signs →
    (∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries) →
    (∀ ρ, D.rank ρ = (basis ρ).1.val) →
    (∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
      2 ≤ d → (ρ,d) ∈ σ.param M → ∀ C : TableShortening M σ ρ d, σ.key.G.SameFamily C.key.G →
      OrbitRow.{t,v,k,i,g,r,o,a,w,u,z,b} (R.transfer G.extension) D M G.degree jac C) →
    (∀ jac, D.Actual jac → ∀ code, ∀ (σ : TableOcc B) ρ d,
      2 ≤ d → Odd ((σ.param M).count (ρ,d)) →
      (tableSpectrum B M code jac).power ρ d σ ((σ.param M).count (ρ,d)) = 0 →
      Nonempty (InitialBounded.Segment (starFamilySpectrum M code jac σ) ρ d)) →
    Nonempty (StarSegmentGeometry.{t,v,k,i,g,max g u r,o,w,u,max ((max g u r)+1) g v}
      (F := F) D G.degree M basis)

end Langlands.Endoscopy.CoTempered
