import Langlands.Endoscopy.CoTempered.StarSupportTable

/-! # Constructing the table of top derivatives before the segment argument -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow
open scoped Classical
universe t v k i g r o a w u z b

/-- In the bounded system the support and transfer rows already supply
all top derivatives. This table can therefore be used in the calculation
of the interior segment at the split plane. -/
def StarFamilyTopStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    L.ComponentTemperedInput G → StarSpectral.InRange (L.transfer G.extension) G.degree →
    StarTablePairings R G → BlockTraceCatalog B →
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
    ∃ Z : JacquetTable B W, Z.L = M ∧ D.Actual Z.jac

end Langlands.Endoscopy.CoTempered
