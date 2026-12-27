import Langlands.Endoscopy.CoTempered.InitialGeometry
import Langlands.Endoscopy.CoTempered.InitialDirect
import Langlands.Endoscopy.CoTempered.InitialOperators
import Langlands.Endoscopy.CoTempered.MixedAbsent

/-! # The local inputs and isolated induction columns on a Jacquet row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR InitialLanglands
open GeneralLinear MeasureTheory ECR.SymmetricBlocks
open scoped Classical
universe t v k i g r o w u e z j l
set_option maxHeartbeats 4800000

namespace InitialLocal

/-- Comparison of maximal parabolics and normalized exponents for a
single discrete occurrence, with the tests on the Aubert models. -/
def Parabolic {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g (u+1) r,o} K} {W : Type w} [DecidableEq W]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type e} [Field E] [TopologicalSpace E]
    (O : B.Operators.{t,v,k,i,g,max g r,o,u} F) (D : TableJacquetData B E W)
    (T : JacquetTable B W) (X : LocalFieldData E)
    (attached : W → ∀ n, SmoothRep.{0,e,max g (u+1) r} ℂ (GeneralLinear n E) → Prop)
    (x : TableOcc B) : Prop :=
  let L := B.Y.group x.code.1
  letI := LocalGroup.isNonarchimedean L
  ∃ C : ClassicalParabolics E L.X, D.LeviMatch x.code.1 C ∧
    let occurs := C.OccursTwist X (L.model x.code.2) (fun _ _ => True)
    (∀ s, occurs s → 0 ≤ s) ∧ C.GoodParitySupport X (L.model x.code.2) attached (x.param T.L) ∧
    (∀ h : B.C.kind x.code.1 ≠ .evenO,
      InitialFixed.First.{u,g,max g r} (O.chart x.code.1 h) (O.equiv x.code.1 h) x.code.2 occurs) ∧
    (∀ h : B.C.kind x.code.1 = .evenO, (∀ s, ¬ occurs s) → InitialFixed.Full (O.full x.code.1 h) x.code.2)

end InitialLocal

/-- Use positive and zero exponent transfers, the geometric line comparison
and the Aubert calculations on actual inductions on the same row. -/
def InitialLocalStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g (u+1) j e r,o} K}
    [∀ H, SecondCountableTopology (B.Y.group H).X] {W : Type w} [DecidableEq W]
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier) (hσ : σ * σ = 1) (hc : Continuous σ)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max e z,e})
    (unit : ∀ b, (ι b).IsUnitary)
    (C : B.C.G → Type j) (O : B.Operators.{t,v,k,i,g,max g j e r,o,u} F)
    {Λ : Type l} (S : StandardModules.{g,max g (u+1) j e r,l} Λ)
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B))
    (D J : TableJacquetData B E.Carrier W)
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (Q : InitialTower.System.{t,v,k,i,g,max (u+1) j e r,o,w,e} J)
    (use isolated : W → Prop) (X : LocalFieldData E.Carrier)
    (attached : W → ∀ n, SmoothRep.{0,e,max g (u+1) j e r} ℂ (GeneralLinear n E.Carrier) → Prop),
    (∀ x : TableOcc B, x.key.G.degree ≤ Q.cap) → TableAdmissible B →
    D.Actual T.jac → J.Actual N → D.levi = J.levi → D.rank = J.rank →
    (∀ b, use b → HEq (D.seg b 1) (J.seg b 1)) → D.SegAttached X attached → D.AttachedRank attached →
    JacquetHead.Action (B.duality O.models) U →
    (∀ x φ, SeparatesAt (T.familySpectrum x).system φ) →
    (∀ x : TableOcc B, ∃ m, ∃ y : TableIrr B, Standard S (U.symm x.code) m y) →
    (∀ (x : TableOcc B) b d, 2 ≤ d → (b,d) ∈ x.param T.L →
      Nonempty (InitialBounded.Segment (T.familySpectrum x) b d)) →
    (∀ x : TableOcc B, InitialDiscrete T.system x →
      InitialLocal.Parabolic.{t,v,k,i,g,max j e r,o,w,u,e} O D T X attached x) →
    (∀ x : TableOcc B, InitialReduced T.system x →
      Nonempty (MixedAbsent.Row σ hσ hc μ D T.L T.jac ι unit x)) →
    (∀ b (x : TableOcc B), (use b ∧ Q.useAt b x.key.G ∨
      InitialDiscrete T.system x ∧ ∃ d, (b,d) ∈ x.param T.L) →
      ¬ Multiset.replicate 2 (b,1) ≤ x.param T.L →
      Nonempty (InitialRecognition.Transfer σ hσ hc μ J T.L T.jac ι unit b x)) →
    (∀ b, use b → TableJacquetData.ActualInduction.{t,v,k,i,g,max (u+1) j e r,o,w,e} J b 1 (Q.A b)) →
    (∀ b, use b → InitialGeometry.Parabolics.{t,v,k,i,g,max (u+1) j r,o,w,u,e} σ hσ hc J b) →
    (∀ b, use b → InitialGeometry.Packets.{t,v,k,i,g,max (u+1) j r,o,w,e} T Q b) →
    (∀ b, isolated b → ∀ x : TableOcc B, InitialDiscrete T.system x → (∀ d, (b,d) ∉ x.param T.L) →
      Q.useAt b (B.index x.code.1) → (B.index x.code.1).degree + 2 * J.rank b ≤ Q.cap →
      ∀ H (P : TableLevi B E.Carrier H x.code.1 (J.rank b)), J.levi H (J.rank b) x.code.1 = some P →
        InitialColumn.Geometry.{u,j,g,max e r,t,v,k,i,o} C O H
          (TableLevi.induced.{t,v,k,i,g,max (u+1) j e r,o,e} P (J.seg b 1) x.code.2)) →
    InitialDirect.LocalInputs.{g,max (u+1) j e r,i,o,w,t,v,k,l,e} S T U ∧
    ∀ b, use b → N b 1 = T.jac b 1 ∧
      InitialCut.Line.{w,t,v,k,i,g,max (u+1) j e r,o,i,o,o} T b (InitialTower.data Q b) ∧
      (isolated b → InitialMovement T.system T.spectrum.code U.symm b (InitialReconstruction.kept Q b))

end Langlands.Endoscopy.CoTempered
