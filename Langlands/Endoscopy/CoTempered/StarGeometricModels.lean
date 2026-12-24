import Langlands.Endoscopy.CoTempered.StarPowerApplication
import Langlands.Endoscopy.CoTempered.StarLowerBlocks
import Langlands.Endoscopy.CoTempered.StarOrdinarySupport
import Langlands.Endoscopy.CoTempered.StarOrdinaryGood
import Langlands.Endoscopy.CoTempered.JacquetFieldSteps
import Langlands.Endoscopy.CoTempered.JacquetPowerSteps
import Langlands.Endoscopy.CoTempered.JacquetTower
import Langlands.Endoscopy.CoTempered.JacquetDeterminant

/-! # Geometric data for the packet induction on the actual Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne PacketCoordinates
open JacquetBlocks JacquetOccurrence JacquetGamma
open scoped Classical
open NonabelianSystem.DeligneHenniart StarPowerRow ECR Packet.BlockProjection
open Langlands.VirtualRepresentation.Weil
set_option maxHeartbeats 6000000

section
universe t v k i g r o w u z₄ b₀
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {W : Type w} [DecidableEq W] {F : StarFactors.{u}}

/-- Positive powers, vanishing at absent blocks and the odd predecessor
comparison on each family. The target of shortening will be constructed. -/
structure StarGeometricTable (D : TableJacquetData B E W)
    (L : TableLabels B W) (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)) where
  tower : D.Tower
  finite : ∀ H m H' P, D.levi H m H' = some P → P.FiniteSeries
  nonzero : ∀ ρ d, Nontrivial (D.seg ρ d)
  rank : ∀ ρ, D.rank ρ = (basis ρ).1.val
  signs : D.Signs
  diagrams : ∀ jac, D.Actual jac → ∀ (σ : TableOcc B) (ρ : W) (d : ℕ),
    2 ≤ d → (ρ,d) ∈ σ.param L → ∀ C : TableShortening L σ ρ d, σ.key.G.SameFamily C.key.G →
    ∃ Z : Set (Spectrum.ScalarDatum.{t,v,k,i,g,max g (r+1),o} B.S),
      Spectrum.ScalarDatum.Recursion Z ∧ ∀ x, ∃ n ∈ Z, ∃ m ∈ Z,
        Nonempty (Spectrum.JacquetDiagram.{t,v,k,i,g,max g (r+1),o,z₄,i} B.S
          (B.packet σ.key) (B.packet C.key) (C.matrix jac)
          (Finset.univ.filter fun j => C.row.label j = (ρ,d)) x (project C.row.f x) n m)
  pairs : ∀ jac, D.Actual jac → ∀ code, ∀ (σ : TableOcc B) b d,
    2 ≤ d → Odd ((σ.param L).count (b,d)) →
    (tableSpectrum B L code jac).power b d σ ((σ.param L).count (b,d)) = 0 →
    Nonempty (InitialBounded.Segment (starFamilySpectrum L code jac σ) b d)
  absent : ∀ jac, D.Actual jac → ∀ σ,
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,r,o,w,b₀} L σ jac

end

universe u g r i o w t v k a l s f q j z s₁ s₂ h₀ j₀ p₀ z₀ z₄ b₀
section
variable {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {Z : StarRowLabels c}

/-- Factorization along the two derivative words and the whole-packet
model when an even descent has no smaller retained presentation. -/
structure StarGeometricWords (M : StarPowerRow.{u,g,r,i,o,w,t,v,k,a,l,s} c U Z)
    (P : c.X.Parabolics) : Prop where
  even : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
      ∀ τ, M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      ∀ D : JacquetRetained.Smaller c.T τ, ∃ H : JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} U M.T Z D,
      Nonempty (Word.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,max g r,s₁} M C H C.m ((C.t-C.d)/2))
  odd : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseB →
      ∀ τ, M.T.spectrum.prev C.ρ C.d M.D.occ = some τ →
      TableOcc.param M.T.L τ = residualB c.X.φ₀ C.ρ C.d C.m →
      ∀ D : JacquetRetained.Smaller c.T τ, ∃ H : JacquetField.{u,g,r,i,o,w,t,v,k,a,l,s} U M.T Z D,
      Nonempty (Word.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} M C H (C.m-1) 0)
  boundary : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
      ∀ τ, M.T.system.ascend C.ρ C.d M.D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param M.T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      c.X.D.b = 1 → residualA c.X.φ₀ C.ρ C.d C.t C.m = 0 →
      ¬ Nonempty (JacquetRetained.Smaller c.T τ) →
      ∀ Y' : JacquetTarget.{g,max g r,i,o,w,t,v,k,s}
        (PacketTable.Presentation.whole (L.table G.extension) τ.transpose) M.T.L, Y'.occ = τ → Y'.dual = U.J →
      Nonempty (StarPowerRow.Packed.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} (τ := τ) M C Y')

end

/-- The data needed to form the tables and the four branches in each
choice of coordinates on the inducing parameter. -/
def StarGeometricData {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W] : Prop :=
  ∀ c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension))), Function.Surjective c.blocks.basis →
    ∀ Z : StarRowLabels (L := L) (G := G) (A := A) c,
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W,
      Nonempty (StarGeometricTable.{t,v,k,i,g,max g r,o,w,u,z₄,b₀} (F := c.X.D.factors)
        J Z.M c.blocks.basis) ∧
      ∀ H : StarPowerRow (L := L) (G := G) (A := A) c U Z, J.Actual H.T.jac →
      ∃ P : c.X.Parabolics,
        (c.X.Almost P → Nonempty (StarPowerInitial.{u,g,r,i,o,w,t,v,k,a,l,s,h₀,j₀,p₀,z₀} H P)) ∧
        (¬ c.X.Almost P → Nonempty (StarFirstModel c.X c.X.D.factors.E.field P H.T H.D.occ)) ∧
        StarGeometricWords.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂} H P ∧
        (¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseC →
          StarPacketMixed (L.ops G.extension) c.X)

/-- The comparisons used to read ordinary labels and shorten tempered blocks. -/
structure StarGeometricLemmas : Prop where
  lower : StarLowerBlocksStatement.{t,v,k,i,g,max g r,o,u,w,u}
  change : StarBlockChangeStatement.{t,v,k,i,g,max g r,o,u}
  key : StarCatalogKeyStatement.{t,v,k,i,g,max g r,o,u}
  assembly : StarBlockAssemblyStatement.{t}
  direct : DirectSumLStatement.{t}
  matrix : ParityMatrixStatement.{t}
  index : IndexParameterStatement.{t}
  good : StarOrdinaryGoodStatement.{u,g,r,i,o,w,t,v,k,a,l,s}
  support : InitialSupportStatement.{u,g,max g r,i,o,t,v,k,l}
  parity : InitialParityStatement.{u,g,max g r,i,o,t,v,k}
  inf : StarInfinitesimalStatement.{u,g,max g r,i,o,t,v,k,a,l,s}
  complete : CompleteReducibilityStatement.{u}
  lines : StarOrdinarySupportStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  weights : StarWeightSupportStatement.{u}
  rigid : StarTwistRigidityStatement.{u}
  rules : JacquetInduction.Rules.{u,g,r,i,o,w,t,v,k,a,l,s,f,q}

/-- Construct the shortened targets and the recursive comparisons on
the same actual Jacquet table as the initial and mixed comparisons. -/
def StarGeometricModelsStatement : Prop :=
  StarGeometricLemmas.{u,g,r,i,o,w,t,v,k,a,l,s,f,q} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) (G : Index (Quadratic V))
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree)
    (W : Type w) [DecidableEq W],
    let B := L.table G.extension
    U.Assigned → StandardRange B → B.TensorCatalog A.M.rep → PacketCoordinates B →
    B.OrdinaryDeterminants → (∀ b, B.C.arthurDim b = 1 → ∃ d, A.M.Swapped b d) →
    StarCuspidalTrace U.J A.P S A.E.segment → (∀ b, BoundedOnWeil (A.E.weil b)) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular) →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → B.EvenAction x) →
    StarGeometricData.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂,h₀,j₀,p₀,z₀,z₄,b₀} L G A U W →
    StarSegmentModels.{u,g,r,i,o,w,t,v,k,a,l,s,f,q,j,z,s₁,s₂,h₀,j₀,p₀,z₀,z₄} L G A U W

end Langlands.Endoscopy.CoTempered
