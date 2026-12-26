import Langlands.Endoscopy.CoTempered.InitialReconstruction
import Langlands.Endoscopy.CoTempered.InitialAlternating
import Langlands.Endoscopy.CoTempered.InitialParity
import Langlands.Endoscopy.CoTempered.StarFieldLabels

/-! # The initial scalar equation on a chosen Jacquet row -/

noncomputable section
set_option maxHeartbeats 3200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind ECR Packet Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s h j p z

namespace InitialChosen
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ)
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B))

/-- Packet, Jacquet and standard module hypotheses on a table of bounded degree. -/
structure Table (cap : ℕ) : Prop where
  bound : ∀ σ : TableOcc B, σ.key.G.degree ≤ cap
  coverage : ∀ x : TableIrr B, (B.index x.1).degree ≤ cap → (B.Y.group x.1).Tempered x.2 →
    ∃ y : Key K, y.G.Tempered y.ψ ∧ ∃ j : (B.packet y).Occ,
      x = ⟨(B.P y).group,(B.packet y).label j⟩
  levi : InitialTower.StandardLevi B S
  standard : ∀ σ : TableOcc B, ∃ m, ∃ x : TableIrr B, Standard S (U.symm σ.code) m x
  mvw : InitialMVW.Inputs S B
  admissible : TableAdmissible B
  fixed : ∀ σ : TableOcc B, InitialDiscrete T.system σ → U.symm σ.code = σ.code
  absent : ∀ σ : TableOcc B, InitialReduced T.system σ →
    TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,z} T.L σ T.jac
  separate : ∀ σ φ, SeparatesAt (T.familySpectrum σ).system φ
  segment : ∀ (σ : TableOcc B) b d, 2 ≤ d → (b,d) ∈ σ.param T.L →
    Nonempty (InitialBounded.Segment (T.familySpectrum σ) b d)

variable {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}
    (f : Λ → W) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)) (R : InitialTower.System J)

/-- Realizations on the negative Jacquet routes, the full lines to use,
and the action on isolated inductions. -/
structure Routes (use isolated : W → Prop) : Prop where
  moves : InitialMoves.Inputs S f J
  runs : ∀ b, ∃ L : JacquetRun T b, L.U.symm = U.symm ∧ ∀ d, 2 ≤ d → L.N d = N b d
  line : ∀ b, use b → InitialCut.Line.{w,t,v,k,i,g,r,o,h,j,p} T b (InitialTower.data R b)
  zero : ∀ b, use b → AubertDerivative U (N b 1) (T.jac b 1)
  commute : ∀ b, isolated b → AubertDerivative U (R.A b) (R.A b)
  movement : ∀ b, isolated b →
    InitialMovement T.system T.spectrum.code U.symm b (InitialReconstruction.kept R b)
  models : ∀ (σ τ : TableOcc B) b m y, InitialReduced T.system σ → InitialReduced T.system τ →
    (b,1) ∈ T.system.param σ → (T.system.param τ).count (b,1) ≤ 1 → 0 < m + y →
    (N b 1 ^ (m+1)) (single (U.symm σ.code) 1) = 0 →
    ascentJacquet N b m y (single (U.symm σ.code) 1) (U.symm τ.code) ≠ 0 →
    J.Reaches b (U.symm σ.code).1 (m+y) (U.symm τ.code).1 →
    Nonempty (InitialReconstruction.Word S f N R (U.symm σ.code) (U.symm τ.code) b m y)

end InitialChosen

/-- Derive the previous-derivative rule and evaluate the common scalar
equation from the same data, with coverage only in range. -/
def InitialChosenStatement : Prop :=
  JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L)
    (U : Equiv.Perm (TableIrr B)) (cap : ℕ)
    (X : StarFieldModels (c.X.D.factors.place c.T.base) B)
    (σ : Equiv.Perm B.C.Block) (_A : PacketCoordinates B),
    (∀ x, B.Presents x) → (∀ x, ExchangesAt B x σ) →
    ∀ h : Function.Surjective c.blocks.basis,
    T.L = X.temperedLabels σ
      (Equiv.ofBijective c.blocks.basis ⟨c.blocks.basis.injective,h⟩).symm c.X.block →
    (∀ b, B.C.arthurDim b = 1 → ∃ d, X.Swapped b d) →
    (∀ H K, (B.index H).SameFamily (B.index K) →
      (B.index H).degree % 2 = (B.index K).degree % 2 → X.sign H = X.sign K) →
    (∀ ρ, matrixConstituents (c.mark.ordinary.weil (S.dual (S.dual ρ))) =
      matrixConstituents (c.mark.ordinary.weil ρ)) →
    StarCuspidalTrace D.dual (c.X.D.factors.place c.T.base) S c.mark.ordinary.segment →
    JacquetHead.Action D.dual U → InitialChosen.Table.{g,r,i,o,w,t,v,k,l,z} S T U cap →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → Nonempty (JacquetAmbient c T D)) →
    (∀ M : InitialSegmentLabels c, M.f c.mark.ρ = c.X.block →
      (∀ b, matrixConstituents (c.mark.ordinary.weil b) = {c.blocks.basis (M.f b)}) →
      c.X.Almost P → ∃ N, ∃ Y : NegativeModels (fieldData c.X.D.factors.F c.X.D.factors.E)
        (tableDualCode D.dual D.occ) N c.X.dim c.X.φ₀,
      HEq Y.C P ∧
      (letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
       ∃ Q : InitialTower.System Y.N,
       InitialChosen.Routes.{u,g,r,i,o,w,t,v,k,l,h,j,p} S T U M.f N Q
         (fun b => (∃ x : TableOcc B, (b,1) ∈ x.param T.L) ∨ b = c.X.block ∧
           B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀)
         (fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
           B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
           (∀ d, (b,d) ∉ c.X.φ₀)))) →
    T.Previous ∧ (c.X.Almost P → c.X.D.Equation)

end Langlands.Endoscopy.CoTempered
