import Langlands.Endoscopy.CoTempered.InitialRowPackets
import Langlands.Endoscopy.CoTempered.InitialLocal
import Langlands.Endoscopy.CoTempered.InitialOriginal
import Langlands.Endoscopy.CoTempered.InitialWord

/-! # The initial branch at a bounded power row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind ECR InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open GeneralLinear MeasureTheory ECR.SymmetricBlocks InitialAction AubertLevi Finsupp
open scoped Classical
universe u g r i o w t v k a l s j z h
set_option maxHeartbeats 8600000

/-- Parabolic, GL and component models for the original Jacquet table.
The topology of the induction columns is included in `parabolics`. -/
structure InitialRow.Models {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) (u+1) j r,o} K} {W : Type w} [DecidableEq W]
    {R : PacketTable.Transfers.{t,v,k,i,g,max (g+1) (u+1) j r,o,a} B} (ops : R.Operators)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) (hc : Continuous σ)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max u z,u}) (unit : ∀ b, (ι b).IsUnitary)
    (C : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max (g+1) u j r,o,u} F)
    (T : JacquetTable B W) (J : TableJacquetData B E.Carrier W)
    (Q : InitialTower.System.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} J) (use isolated : W → Prop)
    (att : W → ∀ n, SmoothRep.{0,u,max (g+1) (u+1) j r} ℂ (GeneralLinear n E.Carrier) → Prop) : Prop where
  discrete : ∀ x : TableOcc B, InitialDiscrete T.system x →
    InitialLocal.Parabolic.{t,v,k,i,g,max (g+1) j u r,o,w,u,u} O J T ({} : E.TopologicalData).toLocalFieldData att x
  absent : ∀ x : TableOcc B, InitialReduced T.system x →
    Nonempty (MixedAbsent.Row σ hσ hc μ J T.L T.jac ι unit x)
  transfer : ∀ b (x : TableOcc B), (use b ∧ Q.useAt b x.key.G ∨
    InitialDiscrete T.system x ∧ ∃ d, (b,d) ∈ x.param T.L) →
    ¬ Multiset.replicate 2 (b,1) ≤ x.param T.L →
    Nonempty (InitialRecognition.Transfer σ hσ hc μ J T.L T.jac ι unit b x)
  parabolics : ∀ b, use b → InitialGeometry.Parabolics.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u,u} σ hσ hc J b
  charts : ∀ b, use b → ∀ (x : Key K) (j : (B.P x).I), x.G.Tempered x.ψ → T.L.label x j = (b,1) →
    let c := (B.P x).block j
    (∀ y : TableOcc B, Q.useAt b y.key.G ↔ B.C.goodType (B.P y.key).group c) ∧
    InitialPairRows.Charts.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w,u} J ops (J.seg b 1) c
  binary : ∀ b, use b → InitialPairPackets.Binary.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w,u} R J T.L b
  column : ∀ b, isolated b → ∀ x : TableOcc B, InitialDiscrete T.system x → (∀ d, (b,d) ∉ x.param T.L) →
    Q.useAt b (B.index x.code.1) → (B.index x.code.1).degree + 2 * J.rank b ≤ Q.cap →
    ∀ H (P : TableLevi B E.Carrier H x.code.1 (J.rank b)), J.levi H (J.rank b) x.code.1 = some P →
      InitialColumn.Geometry.{u,j,g,max (g+1) u r,t,v,k,i,o} C O H
        (TableLevi.induced.{t,v,k,i,g,max (g+1) (u+1) j r,o,u} P (J.seg b 1) x.code.2)

/-- Produce the local and negative data of the direct initial branch, from
models on the original table and flags only at nonzero Jacquet coefficients. -/
def InitialRowStatement : Prop :=
  StarPresentationCountsStatement.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w,u} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max (g+1) (u+1) j r,o,a,w} →
  StarCuspidalSliceStatement.{u,g,max (g+1) (u+1) j r} → StarProductQuotientStatement.{u,g,max (g+1) (u+1) j r} →
  StarTensorLabelsStatement.{t,v,k,i,g,max (g+1) (u+1) j r,o,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) (u+1) j r,o,a} V) (G : Index (Quadratic V)),
    let R := StarBounded.cut G.degree L
    let B := R.table G.extension
    ∀ [∀ H, SecondCountableTopology (B.Y.group H).X] (C : Comparisons V),
    (L.componentClaims C).Below G → L.ComponentEarly C G → StarTablePairings R G →
    ∀ {Y : Type u} [Group Y] [TopologicalSpace Y] {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)},
    B.TensorCatalog π → PacketCoordinates B → B.OrdinaryDeterminants → StandardRange B → B.TrivialEndpoint →
    ∀ {Λ : Type l} (S : StandardModules.{g,max (g+1) (u+1) j r,l} Λ),
    InitialTower.StandardLevi.{t,v,k,i,g,max (g+1) (u+1) j r,o,l} B S → TableAdmissible B →
    ∀ {A : StarCommonField.{u,g,max (g+1) (u+1) j r,i,o,t,v,k,l} B S} {W : Type w} [DecidableEq W]
      {c : StarPacketCase.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l} (R.ops G.extension) S W
        (starScope R G (A.domain (R.ops G.extension)))}
      {U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) (u+1) j r,o,s} B G.degree}
      {Z : StarRowLabels c} (H : StarPowerRow c U Z) (P : c.X.Parabolics),
    let T := fieldData c.X.D.factors.F c.X.D.factors.E
    let E := c.X.D.factors.E.asPadicField (p := c.X.D.factors.p)
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := T.valuativeExtension
    letI := T.moduleTopology
    let use := fun b => (∃ x : TableOcc B, (b,1) ∈ x.param H.T.L) ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀
    let isolated := fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
      B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (∀ d, (b,d) ∉ c.X.φ₀)
    ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ.trans σ = AlgEquiv.refl) (hc : Continuous σ)
      [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
      (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
      [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
      (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max u z,u}) (unit : ∀ b, (ι b).IsUnitary)
      (I : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max (g+1) u j r,o,u} F)
      (J : TableJacquetData B E.Carrier W) (Q : InitialTower.System.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} J)
      (att : W → ∀ n, SmoothRep.{0,u,max (g+1) (u+1) j r} ℂ (GeneralLinear n E.Carrier) → Prop)
      (hc' : Continuous σ.symm),
    let φ := fun b => dualAction (J.rank b) σ.toRingEquiv hc hc'
    let N := fun b d => transport H.perm (H.T.jac b d)
    let D := reflected.{t,v,k,i,g,max (u+1) j r,o,w,u} J φ
    Q.cap = G.degree → (∀ b, J.rank b = (c.blocks.basis b).1.val) → J.AttachedRank att →
    J.SegAttached T.toLocalFieldData att → J.Actual H.T.jac → U.J = B.duality O.models →
    Entries.{t,v,k,i,g,max (u+1) j r,o,w,u} J φ H.D.dual →
    (∀ b n X, att b n X → ∃ z, InitialDualTrace c.X.D.factors c.blocks.basis b z ∧
      att z n (SmoothRep.pullback (dualAction n σ.toRingEquiv hc hc') X)) →
    (∃ X, HEq X P ∧ J.LeviMatch H.D.occ.code.1 X) →
    (∀ b, use b → TableJacquetData.ActualInduction.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,u} J b 1 (Q.A b)) →
    (∀ x : TableOcc B, ∃ m, ∃ y : TableIrr B, Standard S (H.perm.symm x.code) m y) →
    (∀ (x : TableOcc B) b d, 2 ≤ d → (b,d) ∈ x.param H.T.L →
      Nonempty (InitialBounded.Segment (H.T.familySpectrum x) b d)) →
    InitialRow.Models.{u,g,r,i,o,w,t,v,k,a,j,z} (R.ops G.extension) (E := E) σ hσ hc μ ι unit I O H.T J Q use isolated att →
    (∀ (x y : TableOcc B) b m n, InitialReduced H.T.system x → InitialReduced H.T.system y →
      (b,1) ∈ H.T.system.param x → (H.T.system.param y).count (b,1) ≤ 1 → 0 < m + n →
      (N b 1 ^ (m+1)) (single (H.perm.symm x.code) 1) = 0 →
      ascentJacquet N b m n (single (H.perm.symm x.code) 1) (H.perm.symm y.code) ≠ 0 →
      J.Reaches b (H.perm.symm x.code).1 (m+n) (H.perm.symm y.code).1 →
      ∃ ρ, matrixConstituents (c.mark.ordinary.weil ρ) = {c.blocks.basis b} ∧
        Nonempty (InitialWord.Models.{t,v,k,i,g,max (g+1) (u+1) j r,o,w,l,u,h} S J D
          (H.perm.symm x.code) (H.perm.symm y.code) b ρ m n)) →
    InitialMoves.Inputs.{g,max (g+1) (u+1) j r,i,o,w,t,v,k,l,u} S Z.Z.f D →
    InitialDirect.AtRow.{u,g,max (g+1) (u+1) j r,i,o,w,t,v,k,a,l,s,i,o,o,u} H P

end Langlands.Endoscopy.CoTempered
