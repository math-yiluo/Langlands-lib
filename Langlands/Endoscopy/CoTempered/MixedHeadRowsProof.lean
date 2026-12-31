import Langlands.Endoscopy.CoTempered.MixedHeadRows

/-! # Realization of the two pairs of component maps -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet MixedKeys MixedPlane
open MixedHead MixedDiagonalKeys
open scoped Classical
universe u g r i o w t v k a l m
namespace MixedHead
variable {W : Type w}

private theorem position {C : ECR.Catalog.{t,v,k}} {X Y Z : ECR.Parameter.{t,v,k,i} C}
    {M : MixedBlocks W} {b : W × ℕ+ × ℕ+ → C.Block} (D : Maps X Y Z M b)
    (i : X.I) (j : Y.I) (eq : Y.block j = X.block i)
    (hne : Y.block j ≠ mixedBlock (C := C) M b) :
    ∃ U : Maps X Y Z M b, U.P.keep i = j := by
  obtain ⟨a,rfl⟩ := D.P.idx.surjective j
  rcases a with a|a
  · let σ := Equiv.swap i a
    have h : X.block a = X.block i := (D.P.old _).symm.trans eq
    have fixed (l) : X.block (σ l) = X.block l := by
      by_cases hl : l = i
      · subst l; simpa [σ] using h
      by_cases ha : l = a
      · subst l; simpa [σ] using h.symm
      rw [Equiv.swap_apply_of_ne_of_ne hl ha]
    let P : Places X Y (fun _ : Unit => mixedBlock (C := C) M b) := {
      idx := (Equiv.sumCongr σ (Equiv.refl Unit)).trans D.P.idx
      old := fun l => (D.P.old (σ l)).trans (fixed l)
      new := D.P.new
      total := D.P.total }
    refine ⟨⟨P,D.Q⟩,?_⟩
    change D.P.idx (.inl (σ i)) = _
    simp [σ]
  · exact (hne (D.P.new a)).elim

private theorem goodOfPure {C : ECR.Catalog.{t,v,k}} (X : ECR.Parameter.{t,v,k,i} C)
    (h : X.bad = 0) (b : C.Block) (hb : b ∈ X.blocks) : C.goodType X.group b := by
  simp only [ECR.Parameter.blocks,ECR.Catalog.expand,h,Multiset.map_zero,zero_add,add_zero] at hb
  obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hb
  exact X.good j

private theorem diagonalMem {C : ECR.Catalog.{t,v,k}} (M : MixedBlocks W)
    (b : W × ℕ+ × ℕ+ → C.Block) (j) :
    diagonalBlock (C := C) M b j ∈ (discrete M.diagonal).map b := by
  rw [discrete,Multiset.map_map,MixedBlocks.diagonal]
  cases j with
  | none => exact Multiset.mem_map.mpr ⟨(M.rho,⟨M.n+2,by omega⟩),
      Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)))),rfl⟩
  | some h =>
    rw [dite_eq_left h.down]
    exact Multiset.mem_map.mpr ⟨(M.rho,⟨M.n,h.down⟩),
      Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)),rfl⟩

private theorem extDiag (M : MixedBlocks W) :
    M.extend M.diagonal = ({M with base := M.extend M.base} : MixedBlocks W).diagonal := by
  simp only [MixedBlocks.extend,MixedBlocks.diagonal]
  ac_rfl

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

private theorem recognized (x : Key K) (M : TemperedBlockMultiset W)
    (b : W × ℕ+ × ℕ+ → B.C.Block) (ha : ∀ u, B.C.arthurDim (b u) = u.2.2.val)
    (hx : (B.P x).blocks = (discrete M).map b) (hp : B.Presents x) : x.G.Tempered x.ψ := by
  apply hp.2.mpr
  rw [hx,discrete,Multiset.map_map]
  intro a h
  obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp h
  rw [Function.comp_apply,ha]
  rfl

private theorem align {x y z e : Key K} {q : B.Presentation y} {p : B.Presentation e}
    {M : MixedBlocks W} {b : W × ℕ+ × ℕ+ → B.C.Block} (U : Rows q p x z M b)
    (allLaws : ∀ D : Maps (B.P z) (B.P y) (B.P e) {M with base := M.extend M.base} b, D.Laws)
    (ha : ∀ u, B.C.arthurDim (b u) = u.2.2.val) (h : B.Presentation z)
    (oh : h.t = 1) (oq : q.t = 1) (gl : ∀ i j, h.gl i = q.gl j)
    (one : ∀ j, B.C.arthurDim (q.gl j) = 1) : ∃ R : Rows q p x z M b, R.Aligned h := by
  let I := {i // B.C.goodType (B.P z).group (h.gl i)}
  let J := {j // B.C.goodType (B.P y).group (q.gl j)}
  by_cases hh : Nonempty (I × J)
  · obtain ⟨i,j⟩ := Classical.choice hh
    let a := h.places (.inr (i,false))
    let c := q.places (.inr (j,false))
    have eq : (B.P y).block c = (B.P z).block a := by
      rw [q.inserts,h.inserts,gl i.val j.val]
    have ne : (B.P y).block c ≠ mixedBlock (C := B.C) {M with base := M.extend M.base} b := by
      intro he
      have ha' := congrArg B.C.arthurDim he
      rw [q.inserts,one,mixedBlock,ha] at ha'
      exact absurd ha' (by decide : (1 : ℕ) ≠ 2)
    obtain ⟨D,keep⟩ := position U.ext a c eq ne
    refine ⟨{U with ext := D, extLaws := allLaws D},?_⟩
    intro i' j'
    have hi : i' = i := Subtype.ext (Fin.ext (by have := i'.val.isLt; have := i.val.isLt; omega))
    have hj : j' = j := Subtype.ext (Fin.ext (by have := j'.val.isLt; have := j.val.isLt; omega))
    subst i' j'
    change D.P.erase (Packet.e c) = Packet.e a
    rw [← keep,(allLaws D).old]
  exact ⟨U,fun i j => False.elim (hh ⟨i,j⟩)⟩

end MixedHead

set_option maxHeartbeats 4000000 in
theorem mixedHeadRows : MixedHeadRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,m} := by
  intro diagonal present places maps V grp top K B J Λ S R W dec ok c C I P Y gy ty ρ A shape hc range presents
  let D := MixedShift.replacement c.X C id rfl rfl
  let M := D.blocks
  let N := {M with base := M.extend M.base}
  obtain ⟨e,p,op,gl,ge,gd,bd,pure,be,td,te⟩ := diagonal present P A shape hc range presents
  refine ⟨e,p,op,gl,ge,gd,td,te,?_⟩
  obtain ⟨line,lineEq⟩ := shape
  have ha (z) : B.C.arthurDim (I.block z) = z.2.2.val := by rw [A.adim,lineEq]
  have dim (l n : ℕ+) : B.C.dim (I.block (M.rho,l,n)) = c.X.dim M.rho * l.val * n.val :=
    I.dim _ (.inr ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩) l n
  have hd : (B.P p.residual).group = (B.P P.q.residual).group :=
    B.unique (by rw [B.group_eq,B.group_eq,gd])
  have he : (B.P e).group = (B.P P.y).group := B.unique (by rw [B.group_eq,B.group_eq,ge])
  have good : B.C.goodType (B.P P.q.residual).group (mixedBlock (C := B.C) M I.block) := by
    apply goodOfPure _ P.pure'
    rw [P.inducing',MixedBlocks.residual,Multiset.map_add,Multiset.map_singleton]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
  have diag j : B.C.goodType (B.P p.residual).group (diagonalBlock (C := B.C) M I.block j) := by
    apply goodOfPure _ pure
    rw [bd]
    exact diagonalMem M _ j
  have good' : B.C.goodType (B.P P.y).group (mixedBlock (C := B.C) N I.block) :=
    (range.sign P.y P.q.residual ⟨P.q.same,_,P.q.balance⟩ _).mpr good
  have diag' j : B.C.goodType (B.P e).group (diagonalBlock (C := B.C) N I.block j) :=
    (range.sign e p.residual ⟨p.same,_,p.balance⟩ _).mpr (by
      cases j with
      | none => exact diag none
      | some h => exact diag (some h))
  have by' : (B.P P.y).blocks = N.residual.map I.block := by
    rw [P.ambient']
    apply congrArg (Multiset.map I.block)
    change ({(M.gl.1,M.gl.2,1)} + M.residual) + {(M.dual M.gl.1,M.gl.2,1)} = N.residual
    simp only [N,MixedBlocks.extend,MixedBlocks.residual,Multiset.map_add,Multiset.map_singleton]
    ac_rfl
  have be' : (B.P e).blocks = (discrete N.diagonal).map I.block := by rw [be,extDiag]
  have gl' (j) : P.q.gl j = I.block (c.X.block,c.X.D.factors.b,1) := by
    rw [P.gl',← I.gl,I.swap _ (.inl rfl)]
  have rows (j : Fin P.q.t) (x z : Key K) (r : RankChange P.q.residual.G x.G)
      (r' : RankChange P.y.G z.G) (bx : (B.P x).blocks = (discrete M.base).map I.block)
      (bz : (B.P z).blocks = (B.P x).blocks + {P.q.gl j} + {P.q.gl j}) :
      Nonempty (MixedHead.Rows P.q p x z M I.block) ∧
      ∀ U : Maps (B.P z) (B.P P.y) (B.P e) N I.block, U.Laws := by
    have bz' : (B.P z).blocks = (discrete N.base).map I.block := by
      rw [bz,bx,gl',add_comm ((discrete M.base).map I.block)]
      simp only [N,discrete,MixedBlocks.extend,Multiset.map_add,Multiset.map_singleton]
      rfl
    obtain ⟨⟨T⟩,hT⟩ := maps places (B.P x) (B.P P.q.residual) (B.P p.residual) M I.block
      _ ha dim (range.sign _ _ r) hd good diag bx P.inducing' bd
    obtain ⟨⟨U⟩,hU⟩ := maps places (B.P z) (B.P P.y) (B.P e) N I.block
      _ ha dim (range.sign _ _ r') he good' diag' bz' by' be'
    exact ⟨⟨⟨recognized x _ _ ha bx (presents x),recognized z _ _ ha bz' (presents z),
      T,U,hT T,hU U⟩⟩,hU⟩
  constructor
  · intro j H
    obtain ⟨⟨U⟩,allLaws⟩ := rows j _ _ H.residual H.change H.blocks (by rw [H.ambient,H.blocks])
    refine align U allLaws ha H.p H.one P.one' ?_ ?_
    · intro i k
      rw [H.gl,P.gl',P.gl']
    · intro k
      rw [gl',ha]
      rfl
  · intro empty j H
    refine (rows j H.base H.z H.change (H.restore.change P.q P.one' j rfl H.change) ?_
      H.restore.blocks).1
    have zero : M.base = 0 := Multiset.card_eq_zero.mp (by
      simpa only [MixedReplacement.natBlocks,Multiset.card_map,Multiset.card_zero] using
        congrArg Multiset.card empty)
    rw [H.empty,discrete,zero,Multiset.map_zero,Multiset.map_zero]

end Langlands.Endoscopy.CoTempered
