import Langlands.Endoscopy.CoTempered.StarTableDiagrams
import Langlands.Endoscopy.CoTempered.StarJacquetTableProof

/-! # Assembling recursive Jacquet diagrams on a bounded local packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests
open scoped Classical
universe t v k i g r o a w u z
set_option maxHeartbeats 3000000
namespace StarTableDiagrams
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {M : TableLabels B W} {N : ℕ} {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}

private theorem count_eq {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d) :
    (σ.param M).count (ρ,d) = (Finset.univ.filter fun j => C.row.label j = (ρ,d)).card := by
  rw [TableOcc.param,funext C.source,Multiset.count_map,Finset.card_def,Finset.filter_val]
  simp only [eq_comm]

private structure AtKey (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B) (x : Key K) : Prop where
  arthur : (B.P x).sArthur = 0
  ecr : D.ECR2 x
  pair : B.PairingBijection x
  simple : (B.packet x).MultiplicityFree
  independent : B.Independent x
  component : B.C.kind (B.P x).group = .evenO → B.S.ComponentTests (B.P x).group ∧
    ∃ d : B.S.DetTwist (B.P x).group, Nonempty (B.Action x d)

private def RangeData (D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B) (N : ℕ) : Prop :=
  ∀ x : Key K, x.G.degree ≤ N → x.G.Tempered x.ψ → AtKey D x

private theorem rangeData (L : LocalSystem.{t,v,k,i,g,r,o,a} V) (G : Index (Quadratic V))
    (ht : L.ComponentTemperedInput G) (hp : StarTablePairings L G)
    (hi : LocalIndependenceStatement.{t,v,k,i,g,r,o})
    (ha : ∀ x : Key K, x.G.degree ≤ G.degree → x.G.Tempered x.ψ → (L.table K).EvenAction x) :
    RangeData (L.transfer K) G.degree := by
  rintro ⟨H,rfl,φ⟩ hx tx
  obtain ⟨hc,hs⟩ := ht H hx φ tx
  refine ⟨PacketTable.sArthur_eq_zero hc.1.1 tx, hc.2.2, hp H hx φ tx,
    ((L.table _).componentSubset_iff _).mp hs |>.1, hi.2 _ _, ?_⟩
  intro he
  obtain ⟨_,d,_,_,hd⟩ := ha (H.key φ) hx tx he
  exact ⟨(L.table _).splitComponentTests _, d, hd⟩

variable {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Z : Set (Factor.{t,v,k,i,g,r,o,w,z} M N jac)}

private def readFactor (h : RangeData D N) (b : Factor.{t,v,k,i,g,r,o,w,z} M N jac) :
    StarJacquetFactor.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,z} B.S where
  P := B.P b.x
  Q := B.P b.y
  L := B.packet b.x
  M := B.packet b.y
  copies := b.copies
  simple := (h b.y b.hy b.ty).simple
  index := ((h b.y b.hy b.ty).pair.2 1).choose
  U := TableIrr B
  F := jac b.ρ b.d
  src := tableFiber B (B.P b.x).group
  tgt := tableFiber B (B.P b.y).group
  A := b.A
  start := b.start
  finish := b.finish
  ε := b.ε
  sign := b.sign
  top := b.top
  above := b.above

private theorem transfer
    (ordinary : StarOrdinaryTransferStatement.{t,v,k,i,g,max g (r+1),o,max (r+1) g v,z,max g v,a})
    (analytic : StarTransferTestsStatement.{max (r+1) g v,max (r+1) g v,max (r+1) g v,max g v})
    (tests : StarTableTestsStatement.{t,v,k,i,g,r,o,a})
    (hi : LocalIndependenceStatement.{t,v,k,i,g,r,o}) (h : RangeData D N)
    {x y : Key K} (hx : AtKey D x) (hy : AtKey D y)
    {J : Module.End ℕ (TableIrr B →₀ ℕ)} {copies : Finset (B.P x).I}
    {s : A (B.P x).I} {s' : A (B.P y).I} (hs : Split D Z x y J copies s s') :
    ∃ n ∈ readFactor h '' Z, ∃ p ∈ readFactor h '' Z,
      Nonempty (StarJacquetTransfer (B.packet x) (B.packet y) J (tableFiber B (B.P x).group)
        (tableFiber B (B.P y).group) copies s s' n p) := by
  obtain ⟨n,hn,p,hp,nx,px,ny,py,kn,kp,A₀,hc,ts,tt⟩ := hs
  obtain ⟨T,ht⟩ := tests hi A₀
  have e₀ : Endpoints D x s (X := n.A.stable) (Y := p.A.stable)
      ⟨_,n.start⟩ ⟨_,p.start⟩ := by
    unfold Endpoints
    dsimp only
    rw [← nx, ← px]
    exact ⟨rfl,rfl,(h _ n.hx n.tx).arthur,(h _ p.hx p.tx).arthur⟩
  have e₁ : Endpoints D y s' (X := n.A.stable) (Y := p.A.stable)
      ⟨_,n.finish⟩ ⟨_,p.finish⟩ := by
    unfold Endpoints
    dsimp only
    rw [← ny, ← py]
    exact ⟨rfl,rfl,(h _ n.hy n.ty).arthur,(h _ p.hy p.ty).arthur⟩
  obtain ⟨grades,src⟩ := ht D x s _ _ e₀
  obtain ⟨gr,other⟩ := grades hc
  refine ⟨_,Set.mem_image_of_mem _ hn,_,Set.mem_image_of_mem _ hp,?_⟩
  exact ordinary analytic J _ _ copies s s' (readFactor h n) (readFactor h p) T
    (side D x s) (side D y s') kn kp (hx.ecr _) (hy.ecr _) gr other (src ts)
    ((ht D y s' _ _ e₁).2 tt)

private theorem kind_of_family (B : PacketTable.{t,v,k,i,g,r,o} K)
    {x y : Key K} (h : x.G.SameFamily y.G) :
    B.C.kind (B.P x).group = B.C.kind (B.P y).group := by
  rw [B.kind,B.kind,B.group_eq,B.group_eq]
  generalize x.G = X, y.G = Y at h ⊢
  cases X <;> cases Y <;> simp_all [Index.SameFamily,Index.kind]

end StarTableDiagrams

open StarTableDiagrams
set_option maxHeartbeats 6000000 in
theorem starTableDiagrams : StarTableDiagramsStatement.{t,v,k,i,g,r,o,a,w,u,z} := by
  intro factors bound split ordinary analytic tests hi twist V _ _ L G K ht hp B
    E _ _ W _ D M signs range reg act jac actual σ ρ d _ _ C _ row
  obtain ⟨Z,closed,outer⟩ := row
  have h := rangeData L G ht hp hi act
  have step : ∀ b ∈ readFactor h '' Z, 1 < b.copies.card → b.Step (readFactor h '' Z) := by
    rintro _ ⟨b,hb,rfl⟩ big
    have hx := h b.x b.hx b.tx
    have hy := h b.y b.hy b.ty
    obtain ⟨induce,recursion⟩ := closed b hb big
    refine ⟨induce,hx.simple,hx.pair.1,hx.independent,hy.independent,hx.component,?_,?_⟩
    · intro he
      have he' := (kind_of_family B b.same).trans he
      obtain ⟨_,s,_,_,⟨hs⟩⟩ := act _ b.hx b.tx he'
      obtain ⟨_,t',_,_,⟨ht'⟩⟩ := act _ b.hy b.ty he
      exact (twist D signs jac actual _ _ (reg _ b.hx b.tx he') (reg _ b.hy b.ty he)
        s t' b.ρ b.d b.copies.card).2 hs ht'
    · intro s one
      obtain ⟨s',det,ts⟩ := recursion s one
      exact ⟨s',det,transfer ordinary analytic tests hi h hx hy ts⟩
  obtain ⟨T,recur,compare⟩ := (factors bound split _ step).2
  have hx := h σ.key (range σ) σ.tempered
  have hy := h C.key ((StarTableData.degree_le C).trans (range σ)) C.tempered
  refine ⟨T,recur,?_⟩
  intro x
  unfold TableShortening.matrix
  rw [count_eq C]
  exact compare (B.packet σ.key) (B.packet C.key) (jac ρ d) _ _ _ x (project C.row.f x)
    hx.independent hx.component (transfer ordinary analytic tests hi h hx hy (outer x))

end Langlands.Endoscopy.CoTempered
