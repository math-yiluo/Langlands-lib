import Langlands.Endoscopy.CoTempered.InitialBranch
import Langlands.Endoscopy.CoTempered.InitialExchangeOnSupport

/-! # The initial packet calculation with splitting on the support of induction -/

noncomputable section
set_option maxHeartbeats 2400000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical

universe u g r i o w t v k a l s h j p z

/-- With bounded standard models and compatible field labels, splitting at
an occurring member suffices for the initial scalar equation. -/
def InitialBranchOnSupportStatement : Prop :=
  JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} →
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
      InitialRankOneOnSupport T.system T.spectrum.code U.symm b (T.jac b 1) (I b)) →
    (∀ x, B.Presents x) → BlockTraceCatalog B → JacquetHead.Action D.dual U →
    (∀ (x : Key K), x.G.Tempered x.ψ → ∀ e : StarCoordinates c.X.D.factors x.G c.T.base,
      Nonempty (InitialTemperedLabels T c x e)) →
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → Nonempty (JacquetAmbient c T D)) →
    T.Previous ∧ (c.X.Almost P → c.X.D.Equation)

end Langlands.Endoscopy.CoTempered
