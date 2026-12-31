import Langlands.Endoscopy.CoTempered.StarFamilyBranch
import Langlands.Endoscopy.CoTempered.StarFamilyInputs
import Langlands.Endoscopy.CoTempered.StarOrdinaryCharts
import Langlands.Endoscopy.CoTempered.MixedAbsent

/-! # Twisted characters and one-block comparisons in a bounded family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open Langlands.LocalFactor.CommonClosureWeilDeligne ECR InitialLanglands
open StarPrincipalRow Aubert.General GeneralLinear AubertLevi
open ECR.SymmetricBlocks MeasureTheory PadicField.TopologicalData StarFamilyPositions
open scoped Classical
universe u g r i o w t v k a l s h j p z f₁ q₁ j₂ z₁ s₂ s₃ y b e
set_option maxHeartbeats 8000000

namespace StarFamilyReduction

/-- One cuspidal labeling and Haar system for the twisted characters of all
occurrences in a Jacquet table. -/
def Twisted {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    (D : TableJacquetData B E.Carrier W) (M : TableLabels B W)
    (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) : Prop :=
  letI : ∀ n, MeasurableSpace (GeneralLinear n E.Carrier) := fun _ => borel _
  letI : ∀ n, BorelSpace (GeneralLinear n E.Carrier) := fun _ => ⟨rfl⟩
  letI : ∀ n m, MeasurableSpace (Product n m E.Carrier) := fun _ _ => borel _
  letI : ∀ n m, BorelSpace (Product n m E.Carrier) := fun _ _ => ⟨rfl⟩
  ∃ (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) (hm : ∀ n, (μ n).IsHaarMeasure)
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max u e,u}) (unit : ∀ b, (ι b).IsUnitary),
    letI := hm
    ∀ x, Nonempty (MixedAbsent.Row σ hσ hc μ D M jac ι unit x)

/-- Use the same field involution in the full and interior comparisons
and in the twisted derivatives on noninitial rows. -/
def Data {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
    (A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  let B := L.table G.extension
  ∀ c : StarPacketCase.{u,g,max g u r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels.{u,g,max u r,i,o,w,t,v,k,a,l} (L := L) (G := G) (A := A) c,
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    letI := T.topology
    let E := c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)
    letI := T.valuativeRel
    letI := T.localField
    letI := T.valuativeExtension
    letI := T.moduleTopology
    ∃ (J : TableJacquetData B c.X.D.factors.E.field W)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ
        (GeneralLinear n c.X.D.factors.E.field) → Prop),
      J.SegAttached T.toLocalFieldData attached ∧ J.AttachedRank attached ∧ J.Tower ∧ Nonempty J.Signs ∧
      (∀ H m H' P, J.levi H m H' = some P → P.FiniteSeries) ∧
      (∀ ρ, J.rank ρ = (c.blocks.basis ρ).1.val) ∧
      ∃ (σ : E.Carrier ≃ₐ[c.X.D.factors.F.Carrier] E.Carrier) (hσ : σ * σ = 1) (hc : Continuous σ)
        (hc' : Continuous σ.symm) (use : W → Prop),
      let act := fun ρ => dualAction (J.rank ρ) σ.toRingEquiv hc hc'
      (∀ ρ, use ρ → StarFamilyGeometry.Rank.{t,v,k,i,g,max u r,o,w,u} T J ρ (act ρ)) ∧
      (∀ jac, J.Actual jac → ∀ (x : TableOcc B) (ρ : W) (d : ℕ),
        2 ≤ d → (ρ,d) ∈ x.param Z.M → ∀ C : TableShortening Z.M x ρ d, x.key.G.SameFamily C.key.G →
        StarFamilyGeometry.Transfer.{t,v,k,i,g,max g u r,o,a,w,y,b} (L.transfer G.extension) Z.M
          G.degree jac use C) ∧
      (∀ (x : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → (ρ,d) ∈ x.param Z.M →
        use ρ ∧
        (∀ X, attached ρ (J.rank ρ) X → attached ρ (J.rank ρ) (SmoothRep.pullback (act ρ) X)) ∧
        (∀ l, 1 < l → d-2 ≤ l → l ≤ d →
          StarSegmentRows.Positions.{t,v,k,i,g,max u r,o,w,u} T J ρ l (act ρ)) ∧
        StarOrdinaryCharts.Comparisons.{t,v,k,i,g,r,o,a,w,u} (L.ops G.extension) T J Z.M x ρ d attached ∧
        (J.rank ρ = 1 → d = 3 → InitialPairPackets.Binary.{t,v,k,i,g,max u r,o,a,w,u}
          (L.transfer G.extension) J Z.M ρ)) ∧
      ∀ H : StarPowerRow.{u,g,max u r,i,o,w,t,v,k,a,l,s} (L := L) (G := G) (A := A) c U Z,
      J.Actual H.T.jac →
      (∀ (σ : TableOcc B) ρ d, 2 ≤ d → (ρ,d) ∈ σ.param H.T.L →
        Nonempty (InitialBounded.Segment (H.T.familySpectrum σ) ρ d)) →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → InitialDirect.AtRow.{u,g,max u r,i,o,w,t,v,k,a,l,s,h,j,p,z} H P) ∧
        (¬ c.X.Almost P → StarFirstOccurrence.{u,g,max u r,i,o,w,t,v,k,a,l,s} H P J attached ∧
          Twisted.{u,g,max g u r,i,o,w,t,v,k,e} (E := E) σ hσ hc J Z.M H.T.jac ∧
          StarGeometricWords.{u,g,max u r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃} H P ∧
          ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC → StarPacketMixed (L.ops G.extension) c.X)

end StarFamilyReduction

/-- Recover the family comparisons from twisted characters on the same table
and a single head comparison for each relevant segment. -/
def StarFamilyReductionStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g u r,o,a} V) (G : Index (Quadratic V)),
    L.ComponentTemperedInput G → StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ {Λ : Type l} {S : StandardModules.{g,max g u r,l} Λ}
      (A : StarCommonField.{u,g,max g u r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max g u r,o,s} (L.table G.extension) G.degree)
      (_rows : StarRowModels.{u,g,max u r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A)
      (W : Type w) [DecidableEq W],
    let B := L.table G.extension
    B.TrivialEndpoint → B.TensorCatalog A.M.rep → B.OrdinaryDeterminants →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    StarCuspidalTrace U.J A.P S A.E.segment → (∀ b, BoundedOnWeil (A.E.weil b)) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    TableAdmissible (R.table G.extension) → StarTablePairings R G →
    StarFamilyReduction.Data.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b,e} R G F U' W →
    StarFamilyComparisons.{u,g,max u r,i,o,w,t,v,k,a,l,s,h,j,p,z,f₁,q₁,j₂,z₁,s₂,s₃,y,b}
      R G F U' W

end Langlands.Endoscopy.CoTempered
