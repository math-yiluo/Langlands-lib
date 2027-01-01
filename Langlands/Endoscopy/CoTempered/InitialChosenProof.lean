import Langlands.Endoscopy.CoTempered.InitialChosen
import Langlands.Endoscopy.CoTempered.InitialTableParityProof
import Langlands.Endoscopy.CoTempered.InitialAlternatingProof
import Langlands.Endoscopy.CoTempered.InitialReconstructionProof
import Langlands.Endoscopy.CoTempered.StarFieldLabelsProof
import Langlands.Endoscopy.CoTempered.InitialBranchOnSupportProof

/-! # Assembly of the initial comparison on the chosen row -/

noncomputable section
set_option maxHeartbeats 3200000
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind ECR Packet Finsupp InitialLanglands
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open scoped Classical
universe u g r i o w t v k a l s h j p z

private theorem InitialChosen.atOne {W : Type*} {φ : Multiset (W × ℕ)} {b : W}
    (h : b ∈ initialOnes φ) : (b,1) ∈ φ :=
  (Finset.mem_filter.mp h).2

private theorem InitialChosen.atGap {W : Type*} {φ : Multiset (W × ℕ)} {b : W}
    (h : b ∈ initialGaps φ) : (b,1) ∈ φ :=
  (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2.1

/-- Reconstruct the branch inputs on the retained columns using the given routes
and the common length parity on each line. -/
theorem InitialChosen.reconstruct :
  JacquetProjectionStatement.{g,r,max (g+1) (r+1) v} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} c.blocks T.L)
    (U : Equiv.Perm (TableIrr B)) (cap : ℕ)
    (M : InitialSegmentLabels c) (N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (Y : NegativeModels (fieldData c.X.D.factors.F c.X.D.factors.E)
      (tableDualCode D.dual D.occ) N c.X.dim c.X.φ₀),
    JacquetHead.Action D.dual U → InitialChosen.Table.{g,r,i,o,w,t,v,k,l,z} S T U cap →
    (∀ ρ, M.f (S.dual (S.dual ρ)) = M.f ρ) →
    (∀ x : TableOcc B, Supported S (U.symm x.code)) →
    (∀ x : TableOcc B, ∀ b n m, (b,n) ∈ x.param T.L → (b,m) ∈ x.param T.L → n % 2 = m % 2) →
    letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
    ∀ Q : InitialTower.System Y.N,
       InitialChosen.Routes.{u,g,r,i,o,w,t,v,k,l,h,j,p} S T U M.f N Q
         (fun b => (∃ x : TableOcc B, (b,1) ∈ x.param T.L) ∨ b = c.X.block ∧
           B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧ (b,1) ∉ c.X.φ₀)
         (fun b => b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
           B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
           (∀ d, (b,d) ∉ c.X.φ₀)) →
    let I := InitialReconstruction.kept Q
    InitialBranch.Inputs.{g,r,i,o,w,t,v,k,l,h,j,p,z} S M.f T U N I ∧
    (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → ¬Even c.X.D.b →
      (c.X.block,1) ∉ c.X.φ₀ → InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T I c.X.block) ∧
    (∀ b, (b ∈ initialOnes c.X.φ₀ ∨ b = c.X.block ∧
        B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
        (b,1) ∉ c.X.φ₀) →
      AubertDerivative U (N b 1) (T.jac b 1)) ∧
    (∀ b, (b ∈ initialGaps c.X.φ₀ ∨ b = c.X.block ∧
        B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ ¬Even c.X.D.b ∧
        (∀ d, (b,d) ∉ c.X.φ₀)) →
      AubertDerivative U (I b) (I b) ∧
      InitialRankOneOnSupport T.system T.spectrum.code U.symm b (T.jac b 1) (I b)) := by
  intro project V _ _ K B J Λ S R W _ ok c T D U cap M N Y act table twice supported lengths
  let _ := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  intro Q routes
  have bounded := initialBounded.{w,t,v,k,i,g,max g r,o,h,j,p} T table.separate
  have F : InitialReconstruction.Inputs.{g,r,i,o,w,t,v,k,l,u,h,j,p,z} S M.f T U N Q := by
    refine ⟨twice,table.mvw,table.admissible,Y.actual,routes.moves,routes.runs,?_,supported,
      table.fixed,table.absent,table.separate,table.segment,?_,?_,?_,table.levi,routes.models⟩
    · intro x
      rw [show U.symm x = _ from act x.1 x.2]
    · intro x _ b d h1 hd
      exact Nat.odd_iff.mpr (lengths x b d 1 hd h1)
    · intro x _ b count
      have pos : 0 < (T.system.param x).count (b,1) := by omega
      exact routes.zero b (.inl ⟨x,Multiset.count_pos.mp pos⟩)
    · intro x b h1
      exact routes.line b (.inl ⟨x,h1⟩)
  obtain ⟨_,inputs,comm⟩ := initialReconstruction project F
  let I := InitialReconstruction.kept Q
  have occ (b) (h1 : (b,1) ∈ c.X.φ₀) : ∃ x : TableOcc B, (b,1) ∈ x.param T.L :=
    ⟨D.occ,by rw [D.param]; exact h1⟩
  have cut := initialCut.{max (g+1) (r+1) v,w,t,v,k,i,g,r,o,h,j,p}.2.2 T (InitialTower.data Q)
  refine ⟨inputs,?_,?_,?_⟩
  · intro hg ho ha
    exact cut _ (routes.line _ (.inr ⟨rfl,hg,ho,ha⟩))
  · intro b use
    exact routes.zero b (use.imp_left fun h1 => occ b (InitialChosen.atOne h1))
  · intro b gap
    have commute := comm b (routes.commute b gap)
    have L : InitialBranch.Line.{g,r,i,o,w,t,v,k,h,j,p} T I b := by
      apply cut
      apply routes.line
      rcases gap with hgap | ⟨rfl,hg,ho,ha⟩
      · exact .inl (occ b (InitialChosen.atGap hgap))
      · exact .inr ⟨rfl,hg,ho,ha 1⟩
    exact ⟨commute,(initialAlternating T.system T.spectrum.code U.symm b (T.jac b 1) (I b)
      (bounded.2 b (I b) L.unitary L.packet) commute.symm table.fixed (routes.movement b gap))⟩

theorem initialChosen : InitialChosenStatement.{u,g,r,i,o,w,t,v,k,a,l,s,h,j,p,z} := by
  intro project V _ _ K B J Λ S R W _ ok c P T D U cap X σ A pres hex h heq closed sign double C
    act table ambient hc
  have bounded := initialBounded.{w,t,v,k,i,g,max g r,o,h,j,p} T table.separate
  refine ⟨(bounded.1 table.segment).1,?_⟩
  intro hπ
  obtain ⟨cat,_,labs,M,hm,hb⟩ := starFieldLabels c X σ A pres hex h
  let e := Equiv.ofBijective c.blocks.basis ⟨c.blocks.basis.injective,h⟩
  obtain ⟨lengths,good⟩ := initialTableParity X A σ e.symm c.X.block e.symm.injective pres hex
  have nobad := (good closed C).1
  change T.L = X.temperedLabels σ e.symm c.X.block at heq
  rw [← heq] at lengths labs
  have supported := InitialSupport.supported_bounded X U act C pres (initialParity X closed)
    (fun x => ⟨X.move x,X.agrees x⟩) cap table.bound table.levi sign table.standard table.coverage
  let _ := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  obtain ⟨N,Y,hY,Q,routes⟩ := hc M hm hb hπ
  have twice (ρ) : M.f (S.dual (S.dual ρ)) = M.f ρ := by
    apply c.blocks.basis.injective
    exact Multiset.singleton_inj.mp ((hb _).symm.trans ((double ρ).trans (hb ρ)))
  obtain ⟨inputs,line,zero,gaps⟩ := InitialChosen.reconstruct project c T D U cap M N Y act table
    twice supported lengths Q routes
  let I := InitialReconstruction.kept Q
  exact (initialBranchOnSupport project c P T D M U N I Y hY routes.moves inputs nobad
    line zero gaps pres cat act (fun x => (labs x).2) ambient).2 hπ

end Langlands.Endoscopy.CoTempered
