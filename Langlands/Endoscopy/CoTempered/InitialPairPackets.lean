import Langlands.Endoscopy.CoTempered.InitialPairRows
import Langlands.Endoscopy.CoTempered.InitialGeometry
import Langlands.Endoscopy.CoTempered.InitialInsertion
import Langlands.Endoscopy.CoTempered.InitialPlane
import Langlands.Endoscopy.CoTempered.InitialPlaneLevi
import Langlands.Endoscopy.CoTempered.InitialBinaryTests
import Langlands.Endoscopy.Classification.LocalIndex

/-! # The packet comparisons on a named cuspidal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind GeneralLinear
open Langlands.Aubert.Twisted InitialPairRows
open scoped Classical
universe t v k i g r o s a w e
set_option maxHeartbeats 3000000

/-- Geometry and matching for the exceptional Levi. The torus character
is read on the GL factor of the same projection that defines induction. -/
def InitialPairPackets.Binary {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,max g r,o} K}
    {W : Type w} {E : Type e} [Field E] [TopologicalSpace E]
    (J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B)
    (D : TableJacquetData B E W) (M : TableLabels B W) (b : W) : Prop :=
  ∀ x y : TableOcc B, x.key.G = Index.splitEven 0 → D.rank b = 1 →
    y.key.G = Index.splitEven 1 → y.param M = Multiset.replicate 2 (b,1) →
    let H := B.group y.key
    J.ECR1 y.key ∧ H.AbelianIndexTwo ∧ ∃ L,
      D.levi (B.P y.key).group (D.rank b) (B.P x.key).group = some L ∧ Subsingleton L.U ∧
      ∃ (h : L.P = H.identity.toSubgroup) (d : IndexTwo H.identity.toSubgroup)
        (χ : H.identity.toSubgroup →* ℂˣ), (∀ z, χ (d.conjugation z) = χ z) ∧
        InitialBinaryTests.Matching J y χ ∧ ∃ u : D.seg b 1, u ≠ 0 ∧ ∀ z : L.P,
          (D.seg b 1).representation (L.equiv (L.decomp.projection z)).1 u =
            (χ (Subgroup.inclusion h.le z) : ℂ) • u

/-- Use actual induction counts, the tempered compatibility of ordinary
presentations and the principal matching tests at the split plane. -/
def InitialPairPacketsStatement : Prop :=
  StarCatalogKeyStatement.{t,v,k,i,g,max g e r,o,s} → StarBlockAssemblyStatement.{t} →
  DirectSumLStatement.{t} → ParityMatrixStatement.{t} → IndexParameterStatement.{t} →
  StarPresentationCountsStatement.{t,v,k,i,g,max e r,o,a,w,e} →
  StarPairMultiplicityStatement.{t,v,k,i,g,max g e r,o,a,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g e r,o} K} {Y : Type s} [Group Y] [TopologicalSpace Y]
    {π : ∀ b, ARep nonarchimedean Y (B.C.dim b)} (_C : B.TensorCatalog π)
    (_A : PacketCoordinates B), B.OrdinaryDeterminants → StandardRange B →
    (∀ x, B.Presents x) → B.TrivialEndpoint →
    ∀ {W : Type w} [DecidableEq W] {p : ℕ} [Fact p.Prime] {E : PadicField.{e} p}
      [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
      [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
      {J : PacketTable.Transfers.{t,v,k,i,g,max g e r,o,a} B} (O : J.Operators)
      (D : TableJacquetData B E.Carrier W) (T : JacquetTable B W)
      (Q : InitialTower.System.{t,v,k,i,g,max e r,o,w,e} D) (b : W)
      (t₀ : Key K) (j : (B.P t₀).I), let c := (B.P t₀).block j
      InitialPairNames.Names T.L D.rank → t₀.G.Tempered t₀.ψ → T.L.label t₀ j = (b,1) →
      (∀ x : TableOcc B, Q.useAt b x.key.G ↔ B.C.goodType (B.P x.key).group c) →
      (∀ x : TableOcc B, x.key.G.degree ≤ Q.cap) →
      (∀ x : Key K, x.G.degree ≤ Q.cap → x.G.Tempered x.ψ → B.PairingBijection x) →
      (∀ x : TableOcc B, x.key.G.degree < Q.cap → B.UnitaryMembers x.key) →
      (∀ y : TableOcc B, ∀ p : B.Presentation y.key, p.t = 1 → (∀ j, p.gl j = c) → O.Compatible y.key) →
      Charts.{t,v,k,i,g,max e r,o,a,w,e} D O (D.seg b 1) c →
      InitialPairPackets.Binary.{t,v,k,i,g,max e r,o,a,w,e} J D T.L b →
      (D.seg b 1).IsIrreducible → (D.seg b 1).IsAdmissible →
      (∀ H R L, D.levi H (D.rank b) R = some L → L.InductionTopology) →
      TableJacquetData.ActualInduction.{t,v,k,i,g,max e r,o,w,e} D b 1 (Q.A b) →
      InitialGeometry.Packets T Q b

end Langlands.Endoscopy.CoTempered
