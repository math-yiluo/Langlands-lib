import Langlands.Endoscopy.CoTempered.InitialMVW
import Langlands.Endoscopy.CoTempered.InitialPacking
import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.CoTempered.StarInitialBranch
import Langlands.Endoscopy.CoTempered.InitialMoves
import Langlands.Endoscopy.CoTempered.TableCuspidal

/-! # Construction of the initial comparison on a chosen row -/

noncomputable section
set_option maxHeartbeats 2400000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l s h j p z

namespace InitialBranch
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ))

/-- Data at a single unitary class. The smaller family needs a component
comparison only where the column of induction is nonzero. -/
structure Line (b : W) : Prop where
  unitary : ∀ σ : TableOcc B, (b,1) ∈ σ.param T.L ∨ I b (single σ.code 1) ≠ 0 →
    Nonempty (InitialBounded.Unitary (T.familySpectrum σ) b (I b))
  packet : ∀ x : TableOcc B, InitialDiscrete T.system x → (∀ d, (b,d) ∉ x.param T.L) →
    I b (single x.code 1) ≠ 0 →
    ∃ (D : InitialBounded.Unitary (T.familySpectrum x) b (I b)) (y : (T.familySpectrum x).Rep),
      y.val = x ∧ Nonempty (InitialPairPacket.{w,max t o,max (g+1) (r+1) v,h,j,p}
        (T.familySpectrum x).system (T.familySpectrum x).code b D.A y)

/-- Inputs independent of the distinguished summand. The permutation `U`
takes co-tempered labels to tempered labels. -/
structure Inputs : Prop where
  twice : ∀ ρ, f (S.dual (S.dual ρ)) = f ρ
  mvw : InitialMVW.Inputs S B
  admissible : TableAdmissible B
  runs : ∀ b, ∃ L : JacquetRun T b, L.U.symm = U.symm ∧ ∀ d, 2 ≤ d → L.N d = N b d
  supported : ∀ σ : TableOcc B, Supported S (U.symm σ.code)
  fixed : ∀ σ : TableOcc B, InitialDiscrete T.system σ → U.symm σ.code = σ.code
  absent : ∀ σ : TableOcc B, InitialReduced T.system σ →
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,z} T.L σ T.jac
  separate : ∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ
  segment : ∀ (σ : TableOcc B) b d, 2 ≤ d → (b,d) ∈ σ.param T.L →
    Nonempty (InitialBounded.Segment (T.familySpectrum σ) b d)
  line : ∀ (σ : TableOcc B) b, (b,1) ∈ σ.param T.L → Line.{g,r,i,o,w,t,v,k,h,j,p} T I b
  models : ∀ (σ τ : TableOcc B) b k y, InitialReduced T.system σ → InitialReduced T.system τ →
    (b,1) ∈ T.system.param σ → (∀ d, (b,d) ∈ T.system.param σ → Odd d) →
    (T.system.param τ).count (b,1) ≤ 1 → 0 < k + y →
    (N b 1 ^ (k+1)) (single (U.symm σ.code) 1) = 0 →
    ascentJacquet N b k y (single (U.symm σ.code) 1) (U.symm τ.code) ≠ 0 →
    Nonempty (InitialPacking.Models S f N I (U.symm σ.code) (U.symm τ.code) b k y)

end InitialBranch

/-- Derive the initial comparison and the preceding derivative rule on
the same row, using bounded induction, Jacquet transfer and ordered models. -/
def InitialBranchStatement : Prop :=
  InitialMVWStatement.{g,max g r,i,o,w,t,v,k,l} →
  InitialMovesStatement.{g,r,i,o,w,t,v,k,l,u} →
  InitialPackingStatement.{g,r,i,o,w,t,v,k,l} →
  JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} →
  InitialBoundedStatement.{w,t,v,k,i,g,max g r,o,h,j,p} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L)
    (M : InitialSegmentLabels c) (U : Equiv.Perm (TableIrr B))
    (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (I : W → Module.End ℕ (TableIrr B →₀ ℕ))
    (Y : NegativeModels (fieldData c.X.D.factors.F c.X.D.factors.E)
      (tableDualCode D.dual D.occ) N c.X.dim c.X.φ₀),
    HEq Y.C P →
    (letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
     InitialMoves.Inputs S M.f Y.N) →
    InitialBranch.Inputs.{g,r,i,o,w,t,v,k,l,h,j,p,z} S M.f T U N I →
    (∀ (x : TableOcc B) (y : Key K) (i : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group,(B.packet y).label i⟩ → (B.P y).bad = 0) →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → ¬Even c.X.D.b →
      (c.X.block,1) ∉ c.X.φ₀ → InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T I c.X.block) →
    (∀ b, (b ∈ initialOnes c.X.φ₀ ∨ b = c.X.block ∧
        B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
        (b,1) ∉ c.X.φ₀) →
      AubertDerivative U (N b 1) (T.jac b 1)) →
    (∀ b, (b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
        B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
        (∀ d, (b,d) ∉ c.X.φ₀)) →
      AubertDerivative U (I b) (I b) ∧
      InitialRankOne T.system T.spectrum.code U.symm b (T.jac b 1) (I b)) →
    T.Previous ∧ Nonempty (InitialBranchComparison c P T D M U N I)

end Langlands.Endoscopy.CoTempered
