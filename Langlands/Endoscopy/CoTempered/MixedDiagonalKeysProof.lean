import Langlands.Endoscopy.CoTempered.MixedDiagonalKeys

/-! # Realizing the two diagonal corrections at unchanged ranks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedKeys MixedReplacement
open scoped Classical
universe u g r i o w t v k a l m
namespace MixedDiagonalKeys

variable {W : Type w}

private def valid (a : W → ℕ → Prop) (T : MixedReplacement.Blocks W) : Prop :=
  ∀ z ∈ T, a z.1 ((z.2.1.val + z.2.2.val - 1) % 2)

private theorem diagValid (a : W → ℕ → Prop) (D : MixedBlocks W) (h : valid a D.residual) :
    valid a (discrete D.diagonal) := by
  have hm := h (D.rho,⟨D.n+1,by omega⟩,2) (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))
  change a D.rho ((D.n+1+2-1)%2) at hm
  intro z hz
  obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hz
  rw [MixedBlocks.diagonal] at hb
  rcases Multiset.mem_add.mp hb with h₁ | h₂
  · rcases Multiset.mem_add.mp h₁ with h₃ | h₃
    · exact h _ (Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨b,h₃,rfl⟩)))
    obtain rfl := Multiset.mem_singleton.mp h₃
    change a D.rho ((D.n+2+1-1)%2)
    exact hm
  · split at h₂
    · obtain rfl := Multiset.mem_singleton.mp h₂
      change a D.rho ((D.n+1-1)%2)
      rwa [show (D.n+1-1)%2 = (D.n+1+2-1)%2 by omega]
    · exact (Multiset.notMem_zero _ h₂).elim

private theorem diagDegree (dim : W → ℕ) (D : MixedBlocks W) :
    degree dim (discrete D.diagonal) = degree dim D.residual := by
  simp only [degree,discrete,MixedBlocks.diagonal,MixedBlocks.residual,Multiset.map_add,
    Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton,PNat.mk_coe,PNat.one_coe,
    show (2 : ℕ+).val = 2 from rfl,mul_one]
  split
  · simp only [Multiset.map_singleton,Multiset.sum_singleton,PNat.mk_coe,PNat.one_coe,mul_one]
    ring
  · rename_i h
    simp only [show D.n = 0 by omega,Multiset.map_zero,Multiset.sum_zero,add_zero]
    ring

private theorem diagDet {G : Type*} [CommMonoid G] (χ : W → G) (D : MixedBlocks W) :
    ((discrete D.diagonal).map fun z => χ z.1 ^ (z.2.1.val * z.2.2.val)).prod =
      (D.residual.map fun z => χ z.1 ^ (z.2.1.val * z.2.2.val)).prod := by
  simp only [discrete,MixedBlocks.diagonal,MixedBlocks.residual,Multiset.map_add,
    Multiset.prod_add,Multiset.map_singleton,Multiset.prod_singleton,PNat.mk_coe,PNat.one_coe,
    show (2 : ℕ+).val = 2 from rfl,mul_one]
  split
  · simp only [Multiset.map_singleton,Multiset.prod_singleton,PNat.mk_coe,PNat.one_coe,mul_one]
    rw [mul_assoc,← pow_add,show D.n + 2 + D.n = (D.n+1)*2 by omega]
  · rename_i h
    simp [show D.n = 0 by omega]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}

private theorem dimensions (I : Names c) (T : MixedReplacement.Blocks W) (h : valid (allowed c) T) :
    B.C.dimension (T.map I.block) = degree c.X.dim T := by
  rw [ECR.Catalog.dimension,degree,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro z hz
  obtain ⟨n,hn,_⟩ := h z hz
  exact I.dim z.1 (.inr ⟨n,hn⟩) z.2.1 z.2.2

private theorem sameRank {G H : Index (Quadratic V)} (h : RankChange G H)
    (d : G.degree = H.degree + 2 * 0) : H = G := by
  have e := h.same
  cases G <;> cases H <;> simp_all [Index.SameFamily,Index.degree]

end MixedDiagonalKeys
open MixedDiagonalKeys

set_option maxHeartbeats 2200000 in
theorem mixedDiagonalKeys : MixedDiagonalKeysStatement.{u,g,r,i,o,w,t,v,k,a,l,m} := by
  intro present V grp top K B J Λ S R W dec ok c C I P Y grpY topY ρ M shape hc range presents
  let D := MixedShift.replacement c.X C id rfl rfl
  let T := discrete D.blocks.diagonal
  have count : D.φ.count (D.ρ,D.d) = D.k + 2 := by
    change C.m = C.m - 2 + 2
    have := hc.2.2.1
    omega
  obtain ⟨_,_,_,_,_,_,_,restricted,_⟩ := mixedReplacement D c.X.dim (allowed c)
    (fun z hz => ⟨c.blocks.length_pos hz,rfl,z.2,hz,rfl⟩) C.hd C.dt C.parity.symm count
    (C.mem C.t C.dt le_rfl C.parity) (c.blocks.dim_pos (C.mem C.d le_rfl C.dt rfl))
  have hr : valid (allowed c) D.blocks.residual := fun z hz => (restricted z hz).2.1
  have ht := diagValid _ _ hr
  have good (b) (hb : b ∈ T.map I.block) : B.C.goodType (B.P P.q.residual).group b := by
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
    have change : RankChange c.pres.residual.G P.q.residual.G := by rw [P.group₀]; exact P.change₀
    exact (range.sign _ _ change _).mp (I.good _ _ _ (ht z hz))
  have det (hk : K = none) : B.C.det (T.map I.block) = B.C.det (B.P P.q.residual).blocks := by
    rw [P.inducing',I.det hk _ ht,I.det hk _ hr]
    exact diagDet I.χ D.blocks
  have deg : P.q.residual.G.degree = B.C.dimension (T.map I.block) + 2 * 0 := by
    rw [← B.degree,P.inducing',dimensions I _ hr,dimensions I _ ht,diagDegree,mul_zero,add_zero]
  have pos : 0 < B.C.dimension (T.map I.block) := by
    rw [dimensions I _ ht,diagDegree,degree,MixedBlocks.residual,Multiset.map_add,
      Multiset.sum_add,Multiset.map_singleton,Multiset.sum_singleton]
    have h : 0 < c.X.dim D.blocks.rho := c.blocks.dim_pos (C.mem C.d le_rfl C.dt rfl)
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos h (PNat.pos _)) (PNat.pos _))
  let j : Fin P.q.t := ⟨0,by rw [P.one']; decide⟩
  obtain ⟨e,p,one,gl,change,res,de,de₀,base,pure,ambient⟩ :=
    present B range P.q P.one' j (T.map I.block) (P.q.gl j) 0 good det deg (P.q.selfDual j) rfl
      (fun h => False.elim (pos.ne' h))
  have eq : P.q.gl j = I.block (c.X.block,c.X.D.factors.b,1) := by
    rw [P.gl',← I.gl,I.swap _ (.inl rfl)]
  have ext : (B.P e).blocks = (discrete (D.blocks.extend D.blocks.diagonal)).map I.block := by
    rw [ambient,eq,discrete,MixedBlocks.extend,Multiset.map_add,Multiset.map_add,
      Multiset.map_add,Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton,
      Multiset.map_singleton,Multiset.map_singleton,add_comm (T.map I.block)]
    rfl
  obtain ⟨line,hline⟩ := shape
  have temp (x : Key K) (A : TemperedBlockMultiset W) (h : (B.P x).blocks =
      (discrete A).map I.block) : x.G.Tempered x.ψ := by
    apply (presents x).2.mpr
    rw [h,discrete,Multiset.map_map]
    intro b hb
    obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hb
    rw [Function.comp_apply,M.adim,hline]
    rfl
  refine ⟨e,p,one,?_,sameRank change de,sameRank res de₀,base,pure,ext,
    temp _ _ base,temp _ _ ext⟩
  intro i k
  rw [gl,P.gl',P.gl']

end Langlands.Endoscopy.CoTempered
