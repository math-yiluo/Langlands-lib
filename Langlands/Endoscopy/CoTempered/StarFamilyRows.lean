import Langlands.Endoscopy.CoTempered.StarFamilyHeads

/-! # The segment comparison at an arbitrary block of a bounded family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Langlands.VirtualRepresentation.Weil
open ECR StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open StarPairColumn StarHeadPacket StarHeadPair TableJacquetData
open scoped Classical
universe t v k i g r o a w u

/-- Construct the comparison used both at a vanishing odd power and in
standard module reconstruction. There is no condition on the multiplicity. -/
def StarFamilyRowsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    ∀ (C : Comparisons V), (L.componentClaims C).Below G → L.ComponentEarly C G →
    ∀ {W : Type w} [DecidableEq W] {F : StarFactors.{u}}
      {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
      (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) (M : TableLabels B W),
    (∀ x : Key G.extension, Nonempty (StarCoordinates F x.G base)) →
    (∀ x : Key G.extension, x.G.Tempered x.ψ → ∀ e : StarCoordinates F x.G base,
      Nonempty (TemperedBlockLabels M basis x e)) →
    ∀ {p₀ : ℕ} [Fact p₀.Prime] {E : PadicField.{u} p₀} (T : E.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B E.Carrier W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E.Carrier) → Prop),
    D.SegAttached T.toLocalFieldData attached → D.Tower →
    (∀ ρ, D.rank ρ = (basis ρ).1.val) →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (code : Function.Injective (TableOcc.code (B := B))) (σ : TableOcc B) (ρ : W) (d : ℕ),
    2 ≤ d → StarFamilyHeads.Models.{t,v,k,i,g,r,o,a,w,u} (R.ops G.extension) T D M G.degree σ ρ d →
    Nonempty (InitialBounded.Segment (starFamilySpectrum M code jac σ) ρ d)

end Langlands.Endoscopy.CoTempered
