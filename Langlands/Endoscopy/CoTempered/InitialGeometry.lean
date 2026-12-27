import Langlands.Endoscopy.CoTempered.InitialRecognition
import Langlands.Endoscopy.CoTempered.InitialForms
import Langlands.Endoscopy.CoTempered.StarSupportGrades

/-! # The unitary cuspidal line from double cosets and packet identities -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.SymmetricBlocks GeneralLinear MeasureTheory
open BaseChange StarTableQuotient InitialTableLine
open scoped Classical
universe t v k i g r o w u e z
set_option maxHeartbeats 3000000

namespace InitialGeometry
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g e r,o} K} {W : Type w} [DecidableEq W]
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {D : TableJacquetData B E.Carrier W}

/-- The induction parabolics at one rank. Reflection acts by the pinned
involution on GL and trivially on the smaller classical group. -/
structure Parabolics (D : TableJacquetData B E.Carrier W) (b : W) : Prop where
  unimodular : ∀ H (x : (B.Y.group H).X), Measure.modularCharacter x = 1
  topology : ∀ H H' L, D.levi H (D.rank b) H' = some L → L.InductionTopology
  radical : ∀ H H' L, D.levi H (D.rank b) H' = some L →
    Jacquet.Localization.IsLimitOfCompactSubgroups L.U
  admissible : ∀ H H' L, D.levi H (D.rank b) H' = some L → ∀ π : B.S.Irr H,
    (jacquet L ((B.Y.group H).model π)).IsAdmissible
  positions : ∀ H', ∃ H L, D.levi H (D.rank b) H' = some L ∧
    D.SupportPositions b L (glTwistContinuous σ (D.rank b) hσ hc)
      (ContinuousMulEquiv.refl (B.Y.group H').X)

/-- Packet comparisons at the eligible keys. The residual unitary form is
required only at sources of in-range inductions. -/
structure Packets (T : JacquetTable B W) (Q : InitialTower.System.{t,v,k,i,g,max e r,o,w,e} D)
    (b : W) : Prop where
  labels : ∀ x : TableOcc B, ∀ j k, T.L.label x.key j = T.L.label x.key k ↔
    (B.P x.key).block j = (B.P x.key).block k
  pairing : ∀ x : TableOcc B, B.PairingBijection x.key
  present : ∀ x : TableOcc B, (b,1) ∈ x.param T.L → Q.useAt b x.key.G
  raise : ∀ x : TableOcc B, Q.useAt b x.key.G → x.key.G.degree + 2 * D.rank b ≤ Q.cap →
    ∃ y, Addition T Q b x y
  lower : ∀ y : TableOcc B, Q.useAt b y.key.G → Multiset.replicate 2 (b,1) ≤ y.param T.L →
    ∃ x, Addition T Q b x y
  unitary : ∀ x : TableOcc B, Q.useAt b x.key.G → x.key.G.degree + 2 * D.rank b ≤ Q.cap →
    (B.Y.group x.code.1).Unitary x.code.2

end InitialGeometry

open InitialGeometry

/-- Deduce the comparison for a full cuspidal line and for the isolated
pair directly from the geometric and character hypotheses. -/
def InitialGeometryStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g e r,o} K}
    [∀ H, SecondCountableTopology (B.Y.group H).X] {W : Type w} [DecidableEq W]
    {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    [∀ n, MeasurableSpace (GeneralLinear n E.Carrier)] [∀ n, BorelSpace (GeneralLinear n E.Carrier)]
    (μ : ∀ n, Measure (GeneralLinear n E.Carrier)) [∀ n, (μ n).IsHaarMeasure]
    [∀ n m, MeasurableSpace (Product n m E.Carrier)] [∀ n m, BorelSpace (Product n m E.Carrier)]
    (D : TableJacquetData B E.Carrier W) (T : JacquetTable B W)
    (Q : InitialTower.System.{t,v,k,i,g,max e r,o,w,e} D) (b : W)
    (ι : W ↪ ({} : E.TopologicalData).CuspidalDatum.{max e z,e})
    (unit : ∀ b, (ι b).IsUnitary)
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)),
    (∀ x : TableOcc B, x.key.G.degree ≤ Q.cap) → D.Actual N → N b 1 = T.jac b 1 →
    TableJacquetData.ActualInduction.{t,v,k,i,g,max e r,o,w,e} D b 1 (Q.A b) →
    Parabolics σ hσ hc D b → Packets T Q b →
    (∀ x : TableOcc B, Q.useAt b x.key.G → ¬ Multiset.replicate 2 (b,1) ≤ x.param T.L →
      Nonempty (InitialRecognition.Transfer σ hσ hc μ D T.L T.jac ι unit b x)) →
    InitialCut.Line.{w,t,v,k,i,g,max e r,o,i,o,o} T b (InitialTower.data Q b)

end Langlands.Endoscopy.CoTempered
