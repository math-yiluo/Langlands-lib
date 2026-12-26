import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.CoTempered.MixedPresentationProof
import Langlands.Endoscopy.CoTempered.MixedReplacementProof

/-! # Realization of both smaller presentations and their swap -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification MixedReplacement
open scoped Classical
universe u g r i o w t v k a l
namespace MixedKeys

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} (I : Names c)

private def product {G : Type*} [CommGroup G] (χ : W → G) (M : MixedReplacement.Blocks W) : G :=
  (M.map fun z => χ z.1 ^ (z.2.1.val * z.2.2.val)).prod

private theorem swappedProduct {G : Type*} [CommGroup G] (χ : W → G)
    (M : MixedReplacement.Blocks W) : product χ (swap M) = product χ M := by
  unfold product swap
  rw [Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => congrArg (χ z.1 ^ ·) (mul_comm _ _))

private theorem residualProduct [DecidableEq W] {G : Type*} [CommGroup G] (χ : W → G) (D : MixedReplacement W)
    (sq : χ D.ρ ^ 2 = 1) (hd : 2 ≤ D.d) (par : D.d % 2 = D.t % 2)
    (bal : natBlocks D.blocks.base + D.removed = D.φ + D.lower) :
    product χ D.blocks.residual = (D.φ.map fun z => χ z.1 ^ z.2).prod := by
  let wt := fun z : W × ℕ => χ z.1 ^ z.2
  have hlo : (D.lower.map wt).prod = (χ D.ρ ^ (D.d - 2)) ^ D.k := by
    unfold lower
    split
    · simp [wt]
    · simp [show D.d - 2 = 0 by omega]
  have h := congrArg (fun L => (Multiset.map wt L).prod) bal
  simp only [removed, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.map_singleton, Multiset.prod_replicate, Multiset.prod_singleton, hlo] at h
  have endpt : (χ D.ρ ^ D.d) ^ (D.k + 1) * χ D.ρ ^ D.t = (χ D.ρ ^ (D.d - 2)) ^ D.k := by
    rw [← pow_mul, ← pow_add, ← pow_mul]
    have hmul : D.d * D.k = (D.d - 2) * D.k + 2 * D.k := by
      rw [← add_mul, Nat.sub_add_cancel hd]
    rw [pow_eq_pow_mod _ sq, pow_eq_pow_mod ((D.d - 2) * D.k) sq, mul_add, mul_one]
    congr 1
    omega
  change ((natBlocks D.blocks.base).map wt).prod *
      ((χ D.ρ ^ D.d) ^ (D.k+1) * χ D.ρ ^ D.t) = _ at h
  rw [endpt] at h
  have hbase := mul_right_cancel h
  have hm : χ D.ρ ^ ((D.d - 2 + 1) * 2) = 1 := by rw [mul_comm, pow_mul, sq, one_pow]
  have er : product χ D.blocks.residual = ((natBlocks D.blocks.base).map wt).prod *
      χ D.ρ ^ ((D.d - 2 + 1) * 2) := by
    simp [product, MixedBlocks.residual, natBlocks, wt, blocks]
  rw [er,hm,mul_one]
  exact hbase

private def Valid (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (M : MixedReplacement.Blocks W) : Prop :=
  ∀ z ∈ M, allowed c z.1 ((z.2.1.val + z.2.2.val - 1) % 2)

private theorem Valid.swapped {M : MixedReplacement.Blocks W} (h : Valid c M) :
    Valid c (swap M) := by
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
  change allowed c a.1 ((a.2.2.val + a.2.1.val - 1) % 2)
  rw [add_comm]
  exact h a ha

include I in
private theorem originalDet (hk : K = none) :
    B.C.det (B.P c.pres.residual).blocks = (c.X.φ₀.map fun z => I.χ z.1 ^ z.2).prod := by
  let f : (B.P c.pres.residual).I → W × ℕ+ × ℕ+ := fun j => (c.blocks.label j, (1 : ℕ+),
    (⟨_,B.C.arthurPos ((B.P c.pres.residual).block j)⟩ : ℕ+))
  let M := Finset.univ.val.map f
  have orig : M.map I.block = (B.P c.pres.residual).blocks := by
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand, c.blocks.good, Multiset.map_zero,
      zero_add, add_zero, M, Multiset.map_map]
    exact Multiset.map_congr rfl fun j _ => I.original j
  have ha : Valid c M := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hz
    refine ⟨B.C.arthurDim ((B.P c.pres.residual).block j), ?_, ?_⟩
    · rw [c.blocks.blocks, ofFamily]
      exact Multiset.mem_map.mpr ⟨j,hj,rfl⟩
    · simp [f]
  rw [← orig,I.det hk M ha,c.blocks.blocks,ofFamily]
  simp [M, f, Multiset.map_map]

include I in
private theorem good {M : MixedReplacement.Blocks W} (h : Valid c M) :
    ∀ a ∈ M.map I.block, B.C.goodType (B.P c.pres.residual).group a := by
  intro a ha
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp ha
  exact I.good _ _ _ (h z hz)

include I in
private theorem dimension {M : MixedReplacement.Blocks W} (h : Valid c M) :
    B.C.dimension (M.map I.block) = degree c.X.dim M := by
  unfold ECR.Catalog.dimension degree
  rw [Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro z hz
  obtain ⟨n,hn,_⟩ := h z hz
  exact I.dim z.1 (.inr ⟨n,hn⟩) z.2.1 z.2.2

include I in
private theorem flipped {M : MixedReplacement.Blocks W} (h : Valid c M) :
    ((swap M).map I.block).map I.flip = M.map I.block := by
  unfold swap
  rw [Multiset.map_map,Multiset.map_map]
  apply Multiset.map_congr rfl
  intro z hz
  obtain ⟨n,hn,_⟩ := h z hz
  exact I.swap z.1 (.inr ⟨n,hn⟩) z.2.2 z.2.1

private theorem equalIndex {G H L : Index (Quadratic V)} (h : G.SameFamily H)
    (e : G.SameFamily L) (d : H.degree = L.degree) : H = L := by
  have same : H.SameFamily L := by
    cases G <;> cases H <;> cases L <;> simp_all [Index.SameFamily]
  clear h e
  cases H <;> cases L <;> simp_all [Index.SameFamily,Index.degree]

end MixedKeys
open MixedKeys

set_option maxHeartbeats 900000 in
theorem mixedKeys : MixedKeysStatement.{u,g,r,i,o,w,t,v,k,a,l} := by
  intro V _ _ K B J Λ S R W _ ok c C hc range I dual hρ hg hd
  let D := MixedShift.replacement c.X C dual hρ hg
  have hb := C.mem C.d le_rfl C.dt rfl
  have ht := C.mem C.t C.dt le_rfl C.parity
  have hk : D.φ.count (D.ρ,D.d) = D.k + 2 := by
    change C.m = C.m - 2 + 2
    have := hc.2.2.1
    omega
  obtain ⟨_,bal,_,drop,deg,_,_,hr,_⟩ := mixedReplacement D c.X.dim (allowed c)
    (fun z hz => ⟨c.blocks.length_pos hz,hd z hz,z.2,hz,rfl⟩) C.hd C.dt C.parity.symm hk ht
    (c.blocks.dim_pos hb)
  have hv : Valid c D.blocks.residual := fun z hz => (hr z hz).2.1
  let U := D.blocks.residual.map I.block
  let T := (swap D.blocks.residual).map I.block
  let m := (D.k + 1 + (D.t - D.d) / 2) * c.X.dim D.ρ
  have dm : D.dropDegree c.X.dim = 2 * m := mul_assoc _ _ _
  have degu : B.C.dimension U = degree c.X.dim D.blocks.residual := dimension I hv
  have degt : B.C.dimension T = degree c.X.dim D.blocks.residual := by
    refine (dimension I hv.swapped).trans ?_
    unfold degree swap
    rw [Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun _ _ => mul_right_comm _ _ _)
  have eq : c.pres.residual.G.degree = degree c.X.dim D.blocks.residual + 2 * m := by
    rw [c.T.degree₀, ← c.X.degree, ← dm, deg]
    rfl
  have pos : 0 < degree c.X.dim D.blocks.residual := by
    have hp : 0 < c.X.dim D.ρ := c.blocks.dim_pos hb
    simp only [degree, MixedBlocks.residual, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.sum_singleton]
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hp (Nat.succ_pos _)) (by decide))
  have detu (h : K = none) : B.C.det U = B.C.det (B.P c.pres.residual).blocks := by
    rw [I.det h _ hv, originalDet I h]
    exact residualProduct I.χ D (I.square h _ hb) C.hd C.parity.symm bal
  have dett (h : K = none) : B.C.det T = B.C.det (B.P c.pres.residual).blocks := by
    rw [I.det h _ hv.swapped, ← detu h,I.det h _ hv]
    exact swappedProduct I.χ D.blocks.residual
  let b := c.pres.gl c.T.j
  have flip : I.flip b = I.block (c.X.block,c.X.D.factors.b,1) := by
    unfold b
    rw [← I.gl, I.swap _ (.inl rfl)]
  have bdim : B.C.dim (I.flip b) = B.C.dim b := by
    rw [flip, I.dim _ (.inl rfl), show b = _ from I.gl.symm, I.dim _ (.inl rfl)]
    exact mul_right_comm _ _ _
  obtain ⟨x,p,hp,gp,rx,rp,dx,dp,ep,bp,ex⟩ := mixedPresentation B range c.pres c.T.one c.T.j
    T b m (good I hv.swapped) dett (by rw [degt,eq]) (c.pres.selfDual _) rfl
    (by rw [degt]; omega)
  obtain ⟨y,q,hq,gq,ry,rq,dy,dq,eq',bq,ey⟩ := mixedPresentation B range c.pres c.T.one c.T.j
    U (I.flip b) m (good I hv) detu (by rw [degu,eq]) (by rw [flip]; exact I.self) bdim
    (by rw [degu]; omega)
  have swap₀ : (B.P p.residual).blocks.map I.flip = (B.P q.residual).blocks := by
    rw [ep,eq']
    exact flipped I hv
  have ha : D.ambient = {(D.gl.1,D.gl.2,1)} + D.blocks.residual + {(D.gl.1,D.gl.2,1)} := by
    unfold ambient plus minus
    rw [D.glFixed]
  have hgl : I.block (D.gl.1,D.gl.2,1) = I.flip b := flip.symm
  have hgl' : I.block (D.gl.1,1,D.gl.2) = b := I.gl
  refine ⟨⟨x,y,p,q,hp,hq,gp,gq,rx,rp,equalIndex ry.same rx.same (by omega),
    equalIndex rq.same rp.same (by omega),by omega,
    by change p.residual.G.degree = degree c.X.dim D.blocks.residual; omega,
    bp,bq,ep,eq',?_,?_,swap₀,?_⟩⟩
  · rw [ex,ha]
    simp only [T,swap,Multiset.map_add,Multiset.map_singleton,hgl']
    ac_rfl
  · rw [ey,ha]
    simp only [U,Multiset.map_add,Multiset.map_singleton,hgl]
    ac_rfl
  · rw [ex,ey,← ep,← eq',Multiset.map_add,Multiset.map_add,swap₀,Multiset.map_singleton]

end Langlands.Endoscopy.CoTempered
