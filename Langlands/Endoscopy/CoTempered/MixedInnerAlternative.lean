import Langlands.Endoscopy.CoTempered.MixedInnerKeys
import Langlands.Endoscopy.CoTempered.MixedPresentation
import Langlands.Endoscopy.CoTempered.MixedReplacementProof

/-! # The inner presentation and the exceptional endpoint lengths -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification MixedReplacement
open scoped Classical
universe u g r i o w t v k a l
set_option maxHeartbeats 2600000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K}

/-- Retain the given GL block over the indicated tempered remainder. -/
structure InnerPresentation (q : B.Presentation y) (j : Fin q.t) (L : Multiset B.C.Block) where
  z : Key K
  p : B.Presentation z
  one : p.t = 1
  gl : ∀ k, p.gl k = q.gl j
  change : RankChange y.G z.G
  residual : RankChange q.residual.G p.residual.G
  blocks : (B.P p.residual).blocks = L
  pure : (B.P p.residual).bad = 0
  ambient : (B.P z).blocks = L + {q.gl j} + {q.gl j}

private theorem InnerKeys.ordinary {q : B.Presentation y} {j : Fin q.t} (D : InnerKeys q j)
    (one : q.t = 1) (p : B.Presentation D.z) (res : p.residual = D.base)
    (hp : p.t = 1) (gl : ∀ k, p.gl k = q.gl j) : Nonempty (InnerPresentation q j 0) := by
  refine ⟨⟨D.z,p,hp,gl,D.restore.change q one j rfl D.change,?_,?_,?_,?_⟩⟩
  · rw [res]; exact D.change
  · rw [res]; exact D.empty
  · rw [res]
    apply Multiset.card_eq_zero.mp
    have h := congrArg Multiset.card D.empty
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,Multiset.card_add,Multiset.card_zero] at h
    omega
  · rw [zero_add]; exact D.blocks

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} (P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg))

/-- The discrete blocks left after omitting the single block of Arthur length two. -/
def remainder (M : MixedReplacement W) : MixedReplacement.Blocks W := M.blocks.base.map fun z => (z.1,z.2,1)

private theorem positive (L : Multiset B.C.Block) (hne : L ≠ 0) : 0 < B.C.dimension L := by
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [ECR.Catalog.dimension,Multiset.map_cons,Multiset.sum_cons]
  exact Nat.add_pos_left (Nat.mul_pos (B.C.lPos a) (B.C.arthurPos a)) _

private theorem addEvenFactor {G : Type*} [Monoid G] (x a : G) (n : ℕ) (ha : a ^ 2 = 1) :
    x = x * a ^ (n * 2) := by rw [mul_comm n,pow_mul,ha,one_pow,mul_one]

/-- A nonempty remainder keeps its determinant when the mixed block is removed.
Its positive degree rules out the exceptional split plane. -/
private theorem nonemptyRemainder (range : StandardRange B)
    (present : MixedPresentationStatement.{t,v,k,i,g,r,o}) (j : Fin P.q.t)
    (valid : ∀ z ∈ (MixedShift.replacement c.X C dual hρ hg).blocks.residual,
      MixedKeys.allowed c z.1 ((z.2.1.val + z.2.2.val - 1) % 2))
    (hne : natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base ≠ 0) :
    Nonempty (InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C dual hρ hg)).map I.block)) := by
  let M := MixedShift.replacement c.X C dual hρ hg
  let n : ℕ+ := ⟨C.d - 2 + 1,by omega⟩
  let z : W × ℕ+ × ℕ+ := (C.ρ,n,2)
  let L := (remainder M).map I.block
  have eq : M.blocks.residual = remainder M + {z} := rfl
  have blocks : (B.P P.q.residual).blocks = L + {I.block z} := by
    rw [P.inducing',show (MixedShift.replacement c.X C dual hρ hg).blocks.residual = _ from eq,
      Multiset.map_add,Multiset.map_singleton]
  have good (a) (ha : a ∈ L) : B.C.goodType (B.P P.q.residual).group a := by
    have mem : a ∈ (B.P P.q.residual).blocks := by rw [blocks]; exact Multiset.mem_add.mpr (.inl ha)
    simp only [ECR.Parameter.blocks,ECR.Catalog.expand,P.pure',Multiset.map_zero,zero_add,add_zero] at mem
    obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp mem
    exact (B.P P.q.residual).good k
  have det (hk : K = none) : B.C.det L = B.C.det (B.P P.q.residual).blocks := by
    have val : ∀ a ∈ remainder M, MixedKeys.allowed c a.1 ((a.2.1.val + a.2.2.val - 1) % 2) :=
      fun a ha => valid a (Multiset.mem_add.mpr (.inl ha))
    rw [P.inducing',I.det hk _ valid,I.det hk _ val,show M.blocks.residual = _ from eq,
      Multiset.map_add,Multiset.prod_add,Multiset.map_singleton,Multiset.prod_singleton]
    exact addEvenFactor _ (I.χ C.ρ) n.val (I.square hk _ (C.mem C.d le_rfl C.dt rfl))
  have dim : P.q.residual.G.degree = B.C.dimension L + 2 * (c.X.dim C.ρ * n.val) := by
    rw [← B.degree,blocks,ECR.Catalog.dimension,Multiset.map_add,Multiset.sum_add,
      Multiset.map_singleton,Multiset.sum_singleton,I.dim _ (.inr ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩)]
    exact congrArg (_ + ·) (mul_comm _ _)
  have pos : 0 < B.C.dimension L := by
    apply positive (B := B)
    intro h
    apply hne
    apply Multiset.card_eq_zero.mp
    simpa only [L,remainder,natBlocks,Multiset.card_map,Multiset.card_zero] using congrArg Multiset.card h
  obtain ⟨x,p,hp,gl,change,res,_,_,hb,pure,ambient⟩ := present B range P.q P.one' j L (P.q.gl j)
    _ good det dim (P.q.selfDual j) rfl (fun h => False.elim (pos.ne' h))
  exact ⟨⟨x,p,hp,gl,change,res,hb,pure,ambient⟩⟩

/-- The inner induction either has a one-block presentation or is a split
plane over degree zero. In the second case both chain endpoints equal two. -/
theorem innerAlternative (range : StandardRange B) (present : MixedPresentationStatement.{t,v,k,i,g,r,o})
    (hc : C.CaseC) (fixed : ∀ z ∈ c.X.φ₀, dual z.1 = z.1) (j : Fin P.q.t) :
    Nonempty (InnerPresentation P.q j ((remainder (MixedShift.replacement c.X C dual hρ hg)).map I.block)) ∨
    ∃ D : InnerKeys P.q j, D.base.G = Index.splitEven 0 ∧ D.z.G = Index.splitEven 1 ∧
      B.C.dim (P.q.gl j) = 1 ∧ c.X.D.b = 1 ∧ C.d = 2 ∧ C.t = 2 ∧
      natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base = 0 := by
  let M := MixedShift.replacement c.X C dual hρ hg
  have bottom := C.mem C.d le_rfl C.dt rfl
  have count : M.φ.count (M.ρ,M.d) = M.k + 2 := by
    change C.m = C.m - 2 + 2
    have := hc.2.2.1
    omega
  obtain ⟨_,bal,keep,_,_,_,_,restricted,_⟩ := mixedReplacement M c.X.dim (MixedKeys.allowed c)
    (fun z hz => ⟨c.blocks.length_pos hz,fixed z hz,z.2,hz,rfl⟩) C.hd C.dt C.parity.symm count
    (C.mem C.t C.dt le_rfl C.parity) (c.blocks.dim_pos bottom)
  by_cases empty : natBlocks M.blocks.base = 0
  · obtain ⟨D⟩ := innerKeys P range empty j
    rcases D.alternatives range with ⟨base,plane,dim⟩ | ⟨p,res,one,gl⟩
    · have ht : C.t = C.d := by
        symm
        refine Nat.le_antisymm C.dt (le_of_not_gt ?_)
        intro h
        have mem := keep C.d le_rfl h bottom
        rw [empty] at mem
        exact Multiset.notMem_zero _ mem
      have hd : C.d = 2 := by
        rcases hc.1 with h | h
        · exact h
        have mem : (C.ρ,C.d-2) ∈ M.φ + M.lower := Multiset.mem_add.mpr (.inl h)
        rw [← bal,empty,zero_add] at mem
        change (C.ρ,C.d-2) ∈ Multiset.replicate (M.k+1) (C.ρ,C.d) + {(C.ρ,C.t)} at mem
        have ne : C.d-2 ≠ C.d := by have := C.hd; omega
        simp only [ht,Multiset.mem_add,Multiset.mem_singleton,Prod.mk.injEq,ne,and_false,or_false] at mem
        exact False.elim (ne (congrArg Prod.snd (Multiset.eq_of_mem_replicate mem)))
      exact .inr ⟨D,base,plane,dim,length_one P j dim,hd,ht.trans hd,empty⟩
    · have zero : M.blocks.base = 0 := Multiset.card_eq_zero.mp (by
        simpa only [natBlocks,Multiset.card_map,Multiset.card_zero] using congrArg Multiset.card empty)
      left
      change Nonempty (InnerPresentation P.q j ((remainder M).map I.block))
      rw [remainder,zero,Multiset.map_zero,Multiset.map_zero]
      exact D.ordinary P.one' p res one gl
  · exact .inl (nonemptyRemainder P range present j (fun z hz => (restricted z hz).2.1) empty)

end Langlands.Endoscopy.CoTempered.MixedPlane
