import Langlands.Endoscopy.Classification.SwapDerivative

/-! # Discrete changes of Jordan data on the original tempered packets -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection Packet.JordanOrder ECR ECR.DerivativeRank
open scoped Classical
universe u v w i g r o l t m
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

namespace Swap.Blocks
variable {x y : Key K} {d : B.Swap x} {c : B.Swap y} (D : d.Blocks) (E : c.Blocks)
    {T : Type t} {b : T × ℕ}

/-- The surviving occurrences, in the order used on the tempered packets. -/
def originalInclusion (f : (B.P y).I ↪ (B.P x).I) :
    (B.P c.original).I ↪ (B.P d.original).I :=
  (E.index.symm.toEmbedding.trans f).trans D.index.toEmbedding

variable (R : JordanShortening (B.P x).family (B.P y).family b)

theorem original_index (j : (B.P c.original).I) :
    D.index.symm (D.originalInclusion E R.f j) = R.f (E.index.symm j) :=
  D.index.symm_apply_apply _

/-- A shortening in the given coordinates determines a shortening of the
original parameters. The target may have isomorphic occurrences. -/
def originalRow : JordanShortening (B.P d.original).family (B.P c.original).family b where
  length := R.length
  label j := R.label (D.index.symm j)
  pos j := R.pos _
  dim := R.dim
  f := D.originalInclusion E R.f
  missing j := by
    rw [← R.missing]
    apply not_congr
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨_,(D.original_index E R k).symm⟩
    · rintro ⟨k,hk⟩
      refine ⟨E.index k,D.index.symm.injective ?_⟩
      rw [D.original_index, E.index.symm_apply_apply, hk]
  source i j := by
    rw [← R.source, D.iso, D.index.apply_symm_apply, D.index.apply_symm_apply]
  target i j := by
    rw [D.original_index, D.original_index, ← R.target, E.iso,
      E.index.apply_symm_apply, E.index.apply_symm_apply]
  before i := by rw [← R.before, D.dim, D.index.apply_symm_apply]
  after j := by rw [D.original_index, ← R.after, E.dim, E.index.apply_symm_apply]

theorem inclusion_originalRow : D.inclusion E (D.originalRow E R) = R.f := by
  apply Function.Embedding.ext
  intro j
  change D.index.symm (D.originalInclusion E R.f (E.index j)) = R.f j
  rw [D.original_index, E.index.symm_apply_apply]

end Swap.Blocks

namespace AubertFamily
variable {n : ℕ} {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n} {A : U.Bases}

/-- The bases and string lengths classify the good blocks at each key.
This also applies when the packet at a key has no chosen occurrence. -/
structure BaseLabels (A : U.Bases) where
  dim : U.R.Class → ℕ
  size : ∀ x h c j, B.C.lDim ((B.P x).block j) = dim ((A x h c).base j)
  classify : ∀ x h c i j, (B.P x).block i = (B.P x).block j ↔
    ((A x h c).base i, B.C.arthurDim ((B.P x).block i)) =
    ((A x h c).base j, B.C.arthurDim ((B.P x).block j))

namespace Entry
variable {e : U.Entry} {keep : Finset (B.P e.key).I} {a : (B.P e.key).I → ℕ}
    {j : (B.P e.key).I}

def Shrinks (e : U.Entry) (j : (B.P e.key).I) (keep : Finset (B.P e.key).I)
    (a : (B.P e.key).I → ℕ) : Prop :=
  (2 < e.length j ∧ keep = Finset.univ ∧ a = e.lower j) ∨
  (e.length j = 2 ∧ keep = Finset.univ.erase j ∧ a = e.length)

namespace Change
variable (C : e.Change A keep a) (H : BaseLabels A) (hd : e.Discrete A)
    (hs : e.Shrinks j keep a)

private theorem range_iff (k : (B.P e.key).I) : k ∈ Set.range C.f ↔ k ∈ keep := by
  conv_rhs => rw [← C.covers]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]

include hd in
private theorem same_label (k : (B.P e.key).I) :
    (e.base A k, e.length k) = (e.base A j, e.length j) ↔ k = j := by
  constructor
  · intro he
    exact hd.2 k j (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro rfl
    rfl

include hd hs in
private theorem retained_label (k : (B.P C.key).I) :
    ((A C.key C.bound C.co).base k, B.C.arthurDim ((B.P C.key).block k)) =
      shortenLabel (e.base A j, e.length j) (e.base A (C.f k), e.length (C.f k)) := by
  rw [C.base,C.length,shortenLabel]
  have hmem := (C.range_iff (C.f k)).mp ⟨k,rfl⟩
  by_cases he : C.f k = j
  · have ha : a = e.lower j := by
      rcases hs with h | h
      · exact h.2.2
      · rw [he, h.2.1] at hmem
        exact (Finset.notMem_erase _ _ hmem).elim
    simp [he,ha,lower]
  · rw [ite_eq_right (mt (same_label hd _).mp he)]
    rcases hs with h | h
    · rw [congrFun h.2.2 (C.f k), lower, Function.update_of_ne he]
    · rw [congrFun h.2.2 (C.f k)]

/-- In the discrete source only the selected occurrence can have the
selected label. Its shortening can coincide with a retained label. -/
def shortening (C : e.Change A keep a) (H : BaseLabels A) (hd : e.Discrete A)
    (hs : e.Shrinks j keep a) :
    JordanShortening (B.P e.key).family (B.P C.key).family (e.base A j,e.length j) where
  length := by
    change 1 < e.length j
    rcases hs with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  label k := (e.base A k,e.length k)
  pos k := B.C.arthurPos _
  dim := H.dim
  f := C.f
  missing k := by
    rw [C.range_iff, same_label hd]
    change k ∉ keep ↔ k = j ∧ e.length j = 2
    rcases hs with ⟨h,hk,_⟩ | ⟨h,hk,_⟩
    · simp [hk, h.ne']
    · simp [hk,h]
  source k m := H.classify e.key e.bound e.cotempered k m
  target k m := by
    rw [← C.retained_label hd hs k, ← C.retained_label hd hs m]
    exact H.classify C.key C.bound C.co k m
  before k := congrArg (· * e.length k) (H.size e.key e.bound e.cotempered k)
  after k := by
    rw [← C.retained_label hd hs k, ← C.base]
    exact congrArg (· * B.C.arthurDim ((B.P C.key).block k)) (H.size C.key C.bound C.co k)

/-- A supported identity on the two original packets gives the discrete
derivative branch with the specified retained indices and lengths. -/
def derivativeOfSupported (C : e.Change A keep a) (H : BaseLabels A) (hd : e.Discrete A)
    (hs : e.Shrinks j keep a) (allowed : CanShorten e.length (e.base A) e.value j)
    (rnk : ∀ G, B.S.Irr G → ℕ)
    (D : e.row.swap.Blocks) (E : (U.source C.key C.bound C.co).swap.Blocks)
    {V : Type m} {F : Module.End ℕ (V →₀ ℕ)}
    {s : B.S.Irr (B.P e.row.swap.original).group ↪ V}
    {t : B.S.Irr (B.P (U.source C.key C.bound C.co).swap.original).group ↪ V}
    (hl : Function.Injective (B.packet e.row.swap.original).pairing)
    (hm : Function.Bijective (B.packet (U.source C.key C.bound C.co).swap.original).pairing)
    (simple : (B.packet (U.source C.key C.bound C.co).swap.original).MultiplicityFree)
    (hi : B.Independent (U.source C.key C.bound C.co).swap.original)
    (ht : B.C.kind (B.P (U.source C.key C.bound C.co).swap.original).group = .evenO →
      B.S.TwistComparison (B.packet e.row.swap.original)
        (B.packet (U.source C.key C.bound C.co).swap.original) (coeff F 1 s t))
    (identity : B.S.SupportedIdentity (B.packet e.row.swap.original)
      (B.packet (U.source C.key C.bound C.co).swap.original)
      (project (D.originalInclusion E C.f)) (coeff F 1 s t))
    (support : DerivativeRank F 1 s t)
    (drop : ∀ π σ, 0 < F (Finsupp.single (s π) 1) (t σ) →
      rnk (B.P e.row.swap.original).group π =
        1 + rnk (B.P (U.source C.key C.bound C.co).swap.original).group σ) :
    C.Derivative.{u,v,w,i,g,r,o,l,l,m} rnk := by
  refine C.derivativeOfSwap rnk j allowed D E (D.originalRow E (C.shortening H hd hs))
    ?_ (D.inclusion_originalRow E _) ?_ support drop
  · intro k
    simp only [Swap.Blocks.originalRow, shortening, Equiv.symm_apply_apply]
  · exact TopPacketDerivative.of_supported hl hm simple hi ht identity

end Change
end Entry
end AubertFamily
end Langlands.Endoscopy.Classification.PacketTable
