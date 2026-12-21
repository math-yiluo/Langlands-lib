import Langlands.Endoscopy.Classification.SwapWeil
import Langlands.Endoscopy.Classification.SwapShortening
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # Recognition of the same Jordan block at different packet keys -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open CoTempered CoTempered.StarFieldModels Parameter Parameter.LocalKind Packet.JordanOrder
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped Classical
universe u v w i g r o t l a m
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : StarPlace.{t,u} W} {M : StarFieldModels P B}
    {x y : Key K} {b c : B.C.Block} {n : ℕ} {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n}
    {A : U.Bases}

theorem good_mem (x : Key K) (j : (B.P x).I) : (B.P x).block j ∈ (B.P x).blocks :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (Multiset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩))))

private theorem field_trace (h : M.TrivialDeligne x) (hb : b ∈ (B.P x).blocks)
    (w : x.G.Weil) (d z : SL₂) :
    Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),z)).val =
      traceFunction (representative (weilBlock h hb).base) (M.models.weil x.G x.field_eq w) *
      ∑ j, GlobalGL.arthurEntry ⟨_, B.C.arthurPos b⟩ z j j := by
  let X := weilBlock h hb
  let v := M.models.weil x.G x.field_eq w
  obtain ⟨f⟩ := (basisOf_eq_iff X.weil X.simple X.base).mp rfl
  have he : Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),z)).val =
      Matrix.trace ((M.rep b).val ((v,d),z)).val := by
    simpa only [v,MulEquiv.symm_apply_apply] using M.models.trace x.G x.field_eq b v d z
  rw [he, ← traceFunction_eq_of_equiv f]
  have ht : traceFunction X.weil.val v = Matrix.trace ((M.first b).val (v,d)).val := by
    rw [first_eq h hb v d]
    exact Matrix.trace_toLin'_eq _
  rw [ht]
  change (∑ j, ((M.rep b).val ((v,d),z)).val j j) = (∑ j, ((M.first b).val (v,d)).val j j) * _
  refine Eq.trans ((finProdFinEquiv (m := B.C.lDim b) (n := B.C.arthurDim b)).sum_comp
    (fun j => ((M.rep b).val ((v,d),z)).val j j)).symm ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => M.tensor b (v,d) z j j k k

/-- The catalog compares occurrences even across different classical groups. -/
theorem block_iff (cat : BlockTraceCatalog B) (hx : M.TrivialDeligne x) (hy : M.TrivialDeligne y)
    (hb : b ∈ (B.P x).blocks) (hc : c ∈ (B.P y).blocks) : b = c ↔
    ((weilBlock hx hb).base, B.C.arthurDim b) = ((weilBlock hy hc).base, B.C.arthurDim c) := by
  constructor
  · rintro rfl
    rfl
  · intro h
    have ⟨hbase,hl⟩ := Prod.mk.inj h
    apply (cat x y b c).mpr
    intro w w' hw d z
    have he : M.models.weil x.G x.field_eq w = M.models.weil y.G y.field_eq w' := by
      apply Subtype.ext
      rw [M.agrees x, M.agrees y, hw]
    rw [field_trace hx hb, field_trace hy hc, he, hbase]
    exact congrArg (fun n : ℕ+ => traceFunction (representative (weilBlock hy hc).base)
      (M.models.weil y.G y.field_eq w') * ∑ j, GlobalGL.arthurEntry n z j j) (Subtype.ext hl)

/-- A common naming of the simple Weil classes of the family. The paired
part is compared at the level of its infinitesimal multiset. -/
structure WeilLabels (A : U.Bases) (M : StarFieldModels P B) where
  names : U.R.Class ↪ P.Label
  trivial : ∀ (x : Key K), x.G.degree ≤ n → x.G.CoTempered x.ψ → M.TrivialDeligne x
  label : ∀ x h c j, names ((A x h c).base j) = (weilBlock (trivial x h c) (good_mem x j)).base
  paired : ∀ (x : Key K), x.G.degree ≤ n → x.G.CoTempered x.ψ → ∀ b ∈ (B.P x).bad,
    (U.R.classes b).map names = infinitesimalClasses (aClassOf (M.rep b))

namespace WeilLabels
variable (L : WeilLabels A M) (cat : BlockTraceCatalog B)

include L cat in
theorem classify (x : Key K) (h : x.G.degree ≤ n) (p : x.G.CoTempered x.ψ)
    (y : Key K) (k : y.G.degree ≤ n) (q : y.G.CoTempered y.ψ) (i : (B.P x).I) (j : (B.P y).I) :
    (B.P x).block i = (B.P y).block j ↔
      ((A x h p).base i,B.C.arthurDim ((B.P x).block i)) =
      ((A y k q).base j,B.C.arthurDim ((B.P y).block j)) := by
  rw [block_iff cat (L.trivial x h p) (L.trivial y k q) (good_mem x i) (good_mem y j),
    ← L.label, ← L.label, Prod.mk.injEq, Prod.mk.injEq, L.names.injective.eq_iff]

private theorem matrix_rank {G : Type t} [Group G] {d : ℕ} (ρ : G →* ComplexGL d) :
    (matrixObject ρ).rank = d := by
  change Module.finrank ℂ (Fin d → ℂ) = d
  simp

def labels (L : WeilLabels A M) (cat : BlockTraceCatalog B) : BaseLabels A where
  dim z := (L.names z).1.val
  size x h c j := by
    rw [L.label]
    exact (matrix_rank (wdWeil (artinNorm P.F P.E) (M.first _))).symm
  classify x h c := L.classify cat x h c x h c

include L cat in
theorem same {e : U.Entry} {keep : Finset (B.P e.key).I}
    (C : e.Change A keep e.length) (j : (B.P C.key).I) :
    (B.P C.key).block j = (B.P e.key).block (C.f j) :=
  (L.classify cat C.key C.bound C.co e.key e.bound e.cotempered _ _).mpr
    (Prod.ext (C.base j) (C.length j))

include L in
theorem parity (e : U.Entry) (j k : (B.P e.key).I) (h : e.base A j = e.base A k) :
    Even (e.length j) ↔ Even (e.length k) := by
  apply even_iff (L.trivial e.key e.bound e.cotempered) (good_mem e.key j) (good_mem e.key k)
    ((B.P e.key).good j) ((B.P e.key).good k)
  rw [← L.label e.key e.bound e.cotempered j, ← L.label e.key e.bound e.cotempered k]
  exact congrArg L.names h

include L in
theorem positive (e : U.Entry) (h : (B.P e.key).bad ≠ 0) : 0 < (e.data A).paired := by
  obtain ⟨b,hb⟩ := Multiset.exists_mem_of_ne_zero h
  have hm : b ∈ (B.P e.key).blocks := Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
  let X := weilBlock (L.trivial e.key e.bound e.cotempered) hm
  have he := (L.paired e.key e.bound e.cotempered b hb).trans X.weights
  have hn : 0 < ((U.R.classes b).map L.names).card := by
    rw [he]
    let j : Fin (B.C.arthurDim b) := ⟨0,B.C.arthurPos b⟩
    refine Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_sum.mpr ⟨j,Finset.mem_univ _,
      Multiset.mem_singleton_self _⟩⟩
  rw [Multiset.card_map] at hn
  obtain ⟨d,hd⟩ := Multiset.card_pos_iff_exists_mem.mp hn
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨d,Multiset.mem_bind.mpr ⟨b,hb,hd⟩⟩

/-- Supply the parameter conditions for all four branches of the sign reduction. -/
def derivatives (L : WeilLabels A M) (cat : BlockTraceCatalog B) {rank : ∀ G, B.S.Irr G → ℕ}
    (H : Branches.{u,v,w,i,g,r,o,l,a,m} A rank) (hi : ∀ x, B.Independent x)
    (sign : ∀ e : U.Entry, e.sign = (-1 : ℂ) ^ e.supportRank rank)
    (terminal : ∀ e : U.Entry, e.Discrete A → Reduced e.length (e.base A) e.value →
      e.supportRank rank = 0) : Derivatives A :=
  H.derivatives hi sign L.parity (fun e j k hb hl =>
    ((L.labels cat).classify e.key e.bound e.cotempered j k).mpr (Prod.ext hb hl))
    L.positive terminal

end WeilLabels
end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
