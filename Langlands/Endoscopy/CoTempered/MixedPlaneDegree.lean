import Langlands.Endoscopy.CoTempered.MixedInnerPacket
import Langlands.Endoscopy.Classification.BinaryParameter

/-! # Excluding binary residual groups in the split plane comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Langlands.Weil.Local Langlands.Correspondence
open scoped Classical
universe t v k i g r o a u l w
set_option maxHeartbeats 1800000

/-- Temperedness of every split binary parameter, stated over one Weil group. -/
def BinaryTempered (V : Type t) [Group V] [TopologicalSpace V] : Prop :=
  ∀ ψ : (Index.splitEven (Q := Quadratic V) 1).Param, (Index.splitEven 1).Tempered ψ

theorem binaryTempered {p : ℕ} [Fact p.Prime] (F : PadicField.{t} p) (e : ReciprocityCandidate F)
    (parameter : BinaryParameterStatement.{t}) : BinaryTempered (localWeilGroup F) :=
  fun ψ => (parameter F e ψ).1

private theorem plane {Q : Type t} {G : Index Q} (same : G.SameFamily (Index.splitEven 0))
    (deg : G.degree = 2) : G = Index.splitEven 1 := by
  cases G with
  | evenO n η h =>
    change η = none at same
    change 2 * n = 2 at deg
    have : n = 1 := by omega
    subst η n
    rfl
  | _ => contradiction

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {names : MixedKeys.Names c} (P : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))

/-- The mixed summand alone has degree at least two. If the whole residual
parameter were binary this summand would already be an original block
with Arthur length two. -/
theorem residualDegree {j : Fin P.q.t} (D : InnerKeys P.q j) (base : D.base.G = Index.splitEven 0)
    (pres : B.Presents P.q.residual) (binary : BinaryTempered V) :
    2 < P.q.residual.G.degree := by
  let n : ℕ+ := ⟨C.d - 2 + 1,by omega⟩
  let b := names.block (C.ρ,n,2)
  have mem : b ∈ (B.P P.q.residual).blocks := by
    rw [P.inducing', MixedBlocks.residual]
    exact Multiset.mem_map.mpr ⟨_,Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _)),rfl⟩
  have le : B.C.dim b ≤ P.q.residual.G.degree := by
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem mem
    rw [← B.degree, ECR.Catalog.dimension, hs, Multiset.map_cons, Multiset.sum_cons]
    exact Nat.le_add_right _ _
  have mem₀ := C.mem C.d le_rfl C.dt rfl
  have mem₁ := (congrArg (fun m => (C.ρ, C.d) ∈ m) c.blocks.blocks).mp mem₀
  unfold ofFamily at mem₁
  obtain ⟨k,_,eq⟩ := Multiset.mem_map.mp mem₁
  have lab : c.blocks.label k = C.ρ := congrArg Prod.fst eq
  have len : B.C.arthurDim ((B.P c.pres.residual).block k) = C.d := congrArg Prod.snd eq
  have pos : 0 < c.X.dim C.ρ := by rw [← lab, c.blocks.dim]; exact B.C.lPos _
  have dim : B.C.dim b = c.X.dim C.ρ * n.val * 2 := names.dim _ (.inr ⟨C.d,C.mem C.d le_rfl C.dt rfl⟩) _ _
  rw [dim] at le
  have ln : n.val ≤ c.X.dim C.ρ * n.val := Nat.le_mul_of_pos_left _ pos
  by_contra! small
  have low : 2 ≤ P.q.residual.G.degree := (show 1 * 2 ≤ c.X.dim C.ρ * n.val * 2 from
    Nat.mul_le_mul_right 2 (Nat.le_trans n.property ln)).trans le
  have upper : n.val * 2 ≤ 2 := (Nat.mul_le_mul_right 2 ln).trans (le.trans small)
  have hn : n = (1 : ℕ+) := by
    apply Subtype.ext
    exact Nat.le_antisymm (show n.val ≤ 1 by omega) n.property
  have hd : C.d = 2 := by
    have : C.d - 2 + 1 = 1 := congrArg Subtype.val hn
    have := C.hd
    omega
  have same := D.change.same
  rw [base] at same
  have idx := plane same (Nat.le_antisymm small low)
  have temp : P.q.residual.G.Tempered P.q.residual.ψ := by
    generalize P.q.residual = x at idx ⊢
    obtain ⟨G,hG,ψ⟩ := x
    change G = _ at idx
    subst G
    exact binary ψ
  have hit : b = (B.P c.pres.residual).block k := by
    have orig := names.original k
    rw [lab] at orig
    have two : (⟨_,B.C.arthurPos ((B.P c.pres.residual).block k)⟩ : ℕ+) = (2 : ℕ+) := by
      apply Subtype.ext
      exact len.trans hd
    rw [two] at orig
    unfold b
    rwa [hn]
  have ht := pres.2.mp temp b mem
  rw [hit, len, hd] at ht
  contradiction

variable {L : LocalSystem.{t,v,k,i,g,r,o,a} V}

/-- Only the groups of standard degree at most two can trigger the
abelian index-two clause in the component criterion. -/
def BinaryBound (B : PacketTable.{t,v,k,i,g,r,o} K) : Prop :=
  ∀ x : Key K, (B.group x).AbelianIndexTwo → x.G.degree ≤ 2

private theorem regularMembers {G : Index (Quadratic V)} (temp : L.ComponentTemperedInput G)
    (bound : BinaryBound (L.table K)) (x : Key K) (lo : 2 < x.G.degree) (hi : x.G.degree ≤ G.degree)
    (ht : x.G.Tempered x.ψ) : (L.table K).TemperedMembers x := by
  apply ((L.table K).componentMembers_iff_of_not_abelianIndexTwo x
    (fun h => (not_le.mpr lo) (bound x h))).mp
  obtain ⟨H,eq,ψ⟩ := x
  subst K
  exact (((L.table H.extension).componentSubset_iff _).mp (temp H hi ψ ht).2).2

/-- Both diagonal packets in the comparison are away from the binary
exception, even when the inner induction is on the split plane. -/
theorem diagonalMembers {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} (L.ops K) S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {names : MixedKeys.Names c} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    (Q : MixedKeys.Pair c names (MixedShift.replacement c.X C dual hρ hg))
    {j : Fin Q.q.t} (D : InnerKeys Q.q j) (base : D.base.G = Index.splitEven 0)
    (binary : BinaryTempered V) (bound : BinaryBound (L.table K)) (temp : L.ComponentTemperedInput c.key.G)
    {d e : Key K} (gd : d.G = Q.q.residual.G) (ge : e.G = Q.y.G)
    (td : d.G.Tempered d.ψ) (te : e.G.Tempered e.ψ) :
    (L.table K).TemperedMembers d ∧ (L.table K).TemperedMembers e := by
  have lo := residualDegree Q D base (L.presents K _) binary
  have hi : Q.y.G.degree ≤ c.key.G.degree := by rw [Q.group]; exact Q.smaller.le
  have mid : Q.q.residual.G.degree ≤ Q.y.G.degree := by rw [Q.q.balance]; omega
  exact ⟨regularMembers temp bound d (by rw [gd]; exact lo) (by rw [gd]; exact mid.trans hi) td,
    regularMembers temp bound e (by rw [ge]; exact lo.trans_le mid) (by rw [ge]; exact hi) te⟩

end Langlands.Endoscopy.CoTempered.MixedPlane
