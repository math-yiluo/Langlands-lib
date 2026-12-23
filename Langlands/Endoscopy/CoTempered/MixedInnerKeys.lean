import Langlands.Endoscopy.CoTempered.RetainedLevi
import Langlands.Endoscopy.CoTempered.MixedKeys
import Langlands.Endoscopy.Classification.LocalArthurPlaneProof

/-! # The inner keys when the tempered residual multiset is empty -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification PacketCoordinates MixedReplacement
open scoped Classical
universe u g r i o w t v k a l
set_option maxHeartbeats 1800000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {y : Key K} (q : B.Presentation y) (j : Fin q.t)

/-- Delete the mixed summand and keep the distinguished GL pair. The two
keys make sense even when their relation is excluded as a presentation. -/
structure InnerKeys where
  base : Key K
  z : Key K
  change : RankChange q.residual.G base.G
  empty : (B.P base).blocks = 0
  restore : Restores B base z (q.gl j)

namespace InnerKeys

private theorem zeroIndex (G : Index (Quadratic V)) (he : Even G.degree)
    (hs : ∀ n η h, G = .evenO n η h → η = none) :
    ∃ H, RankChange G H ∧ H.degree = 0 := by
  obtain ⟨m,hm⟩ := he
  cases G with
  | oddSO n => exact ⟨.oddSO 0,⟨trivial,n,by simp [Index.degree]⟩,rfl⟩
  | sp n => simp only [Index.degree] at hm; omega
  | evenO n η h => exact ⟨Index.splitEven 0,⟨hs n η h rfl,n,by simp [Index.splitEven,Index.degree]⟩,rfl⟩
  | unitary E n => exact ⟨.unitary E 0,⟨rfl,m,by simp only [Index.degree] at hm ⊢; omega⟩,rfl⟩

/-- An even residual degree and trivial determinant over the base field
allow the empty parameter in this family. -/
theorem of_range (range : StandardRange B) (one : q.t = 1) (he : Even q.residual.G.degree)
    (hd : K = none → B.C.det (B.P q.residual).blocks = 1) : Nonempty (InnerKeys q j) := by
  obtain ⟨G,change,hG⟩ := zeroIndex q.residual.G he (by
    intro n η h eq
    apply range.discriminant q.residual n η h eq
    apply hd
    rw [← q.residual.field_eq, eq]
    rfl)
  obtain ⟨base,eq,hb⟩ := range.range q.residual G change 0 0 (by simp)
    (by simp [ECR.Catalog.dimension,hG]) (by
      intro hk
      simp [range.emptyDet hk,hd hk])
  simp only [Multiset.map_zero,add_zero] at hb
  rw [← eq] at change
  obtain ⟨z,hz⟩ := Restores.of_range range q one j change (fun hk => by
    rw [hb,range.emptyDet hk,hd hk])
  exact ⟨base,z,change,hb,hz⟩

variable {q j} (D : InnerKeys q j)

theorem degree_zero : D.base.G.degree = 0 := by
  rw [← B.degree D.base,D.empty]
  rfl

theorem blocks : (B.P D.z).blocks = {q.gl j} + {q.gl j} := by
  rw [D.restore.blocks,D.empty,zero_add]

theorem degree : D.z.G.degree = 2 * B.C.dim (q.gl j) := by
  rw [← B.degree D.z,D.blocks]
  simp [ECR.Catalog.dimension, two_mul]

/-- Only the split plane forces a direct decomposition instead of a
one-block presentation. -/
theorem alternatives (range : StandardRange B) :
    (D.base.G = Index.splitEven 0 ∧ D.z.G = Index.splitEven 1 ∧ B.C.dim (q.gl j) = 1) ∨
    ∃ p : B.Presentation D.z, p.residual = D.base ∧ p.t = 1 ∧ ∀ i, p.gl i = q.gl j := by
  by_cases h : D.base.G = Index.splitEven 0 ∧ B.C.dim (q.gl j) = 1
  · refine .inl ⟨h.1,?_,h.2⟩
    rw [D.restore.index,h.1,h.2]
    rfl
  exact .inr (D.restore.presentation (q.selfDual j) (range.sign _ _ D.restore.residual)
    (fun h₀ h₁ => h ⟨h₀,h₁⟩))

/-- At degree zero the pairing is constant. Injectivity therefore suffices
for the singleton condition on the base packet. -/
theorem single (hi : Function.Injective (B.packet D.base).pairing) :
    Subsingleton (B.packet D.base).Occ := by
  have he : IsEmpty (B.P D.base).I := Fintype.card_eq_zero_iff.mp (B.no_block D.empty).2
  refine ⟨fun j k => hi ?_⟩
  apply AddChar.ext
  intro s
  obtain ⟨a,rfl⟩ := (B.P D.base).family.centralRelations.mkQ_surjective s
  have ha : a = 0 := funext fun i => isEmptyElim i
  rw [ha,map_zero]
  simp

theorem tempered (present : ∀ x, B.Presents x) (hd : B.C.dim (q.gl j) = 1) :
    D.base.G.Tempered D.base.ψ ∧ D.z.G.Tempered D.z.ψ := by
  have ha : B.C.arthurDim (q.gl j) = 1 := Nat.eq_one_of_mul_eq_one_left hd
  rw [(present D.base).2,(present D.z).2,D.empty,D.blocks]
  simp [ha]

end InnerKeys

private theorem evenPower {G : Type*} [Monoid G] {χ : G} (h : χ ^ 2 = 1) (n : ℕ) :
    χ ^ (n * 2) = 1 := by rw [mul_comm,pow_mul,h,one_pow]

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {W : Type w} [DecidableEq W]
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {I : MixedKeys.Names c} (P : MixedKeys.Pair c I (MixedShift.replacement c.X C dual hρ hg))

/-- In the empty-base mixed step the residual is a single tensor block
with Arthur length two. Its dimension is even and its determinant trivial. -/
theorem innerKeys (range : StandardRange B)
    (empty : natBlocks (MixedShift.replacement c.X C dual hρ hg).blocks.base = 0)
    (j : Fin P.q.t) : Nonempty (InnerKeys P.q j) := by
  let D := MixedShift.replacement c.X C dual hρ hg
  let n : ℕ+ := ⟨C.d - 2 + 1,by omega⟩
  have hb : D.blocks.base = 0 := by
    apply Multiset.card_eq_zero.mp
    simpa only [natBlocks,Multiset.card_map,Multiset.card_zero] using congrArg Multiset.card empty
  have hr : D.blocks.residual = {(C.ρ,n,2)} := by
    rw [MixedBlocks.residual,hb,Multiset.map_zero,zero_add]
    rfl
  have mem := C.mem C.d le_rfl C.dt rfl
  apply InnerKeys.of_range P.q j range P.one'
  · rw [P.group₀,P.degree,hr]
    simp only [MixedReplacement.degree,Multiset.map_singleton,Multiset.sum_singleton]
    exact ⟨c.X.dim C.ρ * n.val, mul_two _⟩
  · intro hk
    rw [P.inducing',hr,I.det hk]
    · simp only [Multiset.map_singleton,Multiset.prod_singleton]
      change I.χ C.ρ ^ (n.val * 2) = 1
      exact evenPower (I.square hk _ mem) n.val
    · intro z hz
      obtain rfl := Multiset.mem_singleton.mp hz
      refine ⟨C.d,mem,?_⟩
      change C.d % 2 = (C.d - 2 + 1 + 2 - 1) % 2
      have := C.hd
      omega

/-- The exceptional dimension forces the original Arthur string to have
length one, as needed by the lower Jacquet calculation. -/
theorem length_one (j : Fin P.q.t) (hd : B.C.dim (P.q.gl j) = 1) : c.X.D.b = 1 := by
  rw [P.gl' j,← I.gl,I.swap _ (.inl rfl),I.dim _ (.inl rfl)] at hd
  exact Nat.eq_one_of_mul_eq_one_left (Nat.eq_one_of_mul_eq_one_right hd)

end Langlands.Endoscopy.CoTempered.MixedPlane
