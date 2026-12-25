import Langlands.Endoscopy.CoTempered.StarJacquetCut
import Langlands.Endoscopy.CoTempered.Initial.Labels
import Langlands.Endoscopy.Parameter.BlockConjugacy
import Langlands.Endoscopy.CoTempered.JacquetBlocks

/-! # Reading a shortened table row from the block multiset -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR JacquetBlocks
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe t v k i g r o w u a

namespace StarJacquetCut
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,r,o} K} {L : TableLabels B W}
  {F : StarFactors.{u}} {base : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
  {basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E)} {x : Key K}
  {e : StarCoordinates F x.G base} (A : TemperedBlockLabels L basis x e)

private theorem rank (j : (B.P x).I) : (basis (L.label x j).1).1.val = A.dim j := by
  have h := A.label j
  unfold matrixConstituents at h
  split at h
  next hc =>
    rw [weilConstituents_irreducible ⟨matrixObject (A.base j),hc⟩ (A.simple j),
      Multiset.singleton_inj] at h
    rw [← h]
    change Module.finrank ℂ (Fin (A.dim j) → ℂ) = A.dim j
    simp
  next => simp at h

include A in
private theorem size (j : (B.P x).I) : (B.P x).family.dim j =
    (basis (L.label x j).1).1.val * (L.label x j).2 := by
  have h := A.trace_eq j 1 1 1
  simp only [← Prod.one_eq_mk, map_one, Units.val_one, Matrix.trace_one, Fintype.card_fin,
    PNat.toPNat'_coe (A.pos j)] at h
  rw [rank A j]
  change B.C.dim ((B.P x).block j) = _
  exact_mod_cast h

include A in
private theorem degree (good : (B.P x).bad = 0) :
    dim (fun z => (basis z).1.val) (Finset.univ.val.map (L.label x)) = x.G.degree := by
  refine Eq.trans ?_ (B.degree x)
  simp only [dim,Catalog.dimension,Parameter.blocks,Catalog.expand,good,Multiset.map_zero,
    zero_add,add_zero,Multiset.map_map]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  exact fun j _ => (size A j).symm

include A in
private theorem related (cat : BlockTraceCatalog B) (j k : (B.P x).I) :
    (B.P x).family.iso.r j k ↔ L.label x j = L.label x k := by
  refine ⟨fun h => ?_, A.faithful cat j k⟩
  change (B.P x).block j = (B.P x).block k at h
  have hp : 0 < A.dim k := by rw [← rank A k]; exact (basis _).1.pos
  obtain ⟨hf,hl⟩ := InitialOrdinary.matchLabel basis
    (m := (L.label x k).2.toPNat') (n := (L.label x j).2.toPNat')
    (A.base j) (A.base k) (A.simple j) (A.simple k) (A.label j) (A.label k) hp (by
      intro w d
      obtain ⟨v,rfl⟩ := e.move.surjective w
      rw [← A.trace_eq j v d 1,← A.trace_eq k v d 1,h])
  refine Prod.ext hf ?_
  exact (PNat.toPNat'_coe (A.pos j)).symm.trans
    ((congrArg Subtype.val hl).trans (PNat.toPNat'_coe (A.pos k)))

section Blocks
open Multiset
variable {ρ : W} {d : ℕ}

private theorem lower (hd : 2 ≤ d) (φ : Multiset (W × ℕ)) :
    lowerBlocks ρ d φ =
      (φ.filter fun x => ¬ (x = (ρ,d) ∧ d = 2)).map (shortenLabel (ρ,d)) := by
  induction φ using Multiset.induction_on with
  | empty => simp [lowerBlocks]
  | @cons z s ih =>
    by_cases he : z = (ρ,d)
    · subst z
      rcases hd.eq_or_lt with rfl | h
      · simpa [lowerBlocks] using ih
      · simp [lowerBlocks,h,h.ne',shortenLabel,replicate_succ] at ih ⊢
        rw [ih]
    · simp [lowerBlocks,he,Ne.symm he,shortenLabel] at ih ⊢
      rw [ih]

private theorem drop (hd : 2 ≤ d) (w : W → ℕ) (φ : Multiset (W × ℕ)) :
    dim w φ = dim w (lowerBlocks ρ d φ) + φ.count (ρ,d) * (2 * w ρ) := by
  rw [lower hd]
  induction φ using Multiset.induction_on with
  | empty => simp [dim]
  | @cons z s ih =>
    by_cases he : z = (ρ,d)
    · subst z
      rcases hd.eq_or_lt with rfl | h
      · rw [filter_cons_of_neg s (by simp),count_cons_self]
        simp only [dim,map_cons,sum_cons] at ih ⊢
        rw [ih]
        ring
      · rw [filter_cons_of_pos s (by simp [h.ne']),map_cons,count_cons_self]
        have eq : w ρ * d = w ρ * (d-2) + 2 * w ρ := by
          nth_rw 1 [← Nat.sub_add_cancel hd]
          ring
        simp only [dim,map_cons,sum_cons,shortenLabel,ite_true] at ih ⊢
        rw [eq,ih]
        ring
    · rw [filter_cons_of_pos s (by simp [he]),map_cons,count_cons_of_ne (Ne.symm he)]
      simp only [dim,map_cons,sum_cons,shortenLabel,ite_eq_right he] at ih ⊢
      rw [ih,add_assoc]

private theorem matchRows {I J : Type*} [Fintype I] [Fintype J] (a : I → W × ℕ) (b : J → W × ℕ)
    (hd : 2 ≤ d) (h : Finset.univ.val.map b = lowerBlocks ρ d (Finset.univ.val.map a)) :
    ∃ f : J ↪ I, (∀ j, b j = shortenLabel (ρ,d) (a (f j))) ∧
      ∀ i, i ∉ Set.range f ↔ a i = (ρ,d) ∧ d = 2 := by
  let keep (i : I) := ¬ (a i = (ρ,d) ∧ d = 2)
  let v : {i // keep i} ↪ I := Function.Embedding.subtype _
  have hv : Finset.univ.map v = Finset.univ.filter keep := by
    ext i
    simp [v]
  have h' : Finset.univ.val.map b = Finset.univ.val.map (shortenLabel (ρ,d) ∘ a ∘ v) := by
    rw [h,lower hd,filter_map,map_map,← Finset.filter_val]
    change (Finset.univ.filter keep).val.map _ = _
    rw [← hv,Finset.map_val,map_map]
    rfl
  obtain ⟨e,he⟩ := exists_equiv_of_map_univ_eq _ _ h'
  refine ⟨e.toEmbedding.trans v,fun j => (he j).symm,fun i => ?_⟩
  have range : i ∈ Set.range (e.toEmbedding.trans v) ↔ keep i := by
    constructor
    · rintro ⟨j,rfl⟩
      exact (e j).property
    · intro hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      exact ⟨j,congrArg Subtype.val hj⟩
  rw [range]
  exact not_not

end Blocks

private theorem continuing {G H M : Index (Quadratic V)} (h : G.SameFamily H)
    (h' : H.SameFamily M) : G.SameFamily M := by
  cases G <;> cases H <;> cases M <;> simp_all [Index.SameFamily]

private theorem along {E : Type a} [Field E] [TopologicalSpace E] {D : TableJacquetData B E W}
    (tower : D.Tower) {ρ : W} {H M : B.C.G} {n : ℕ} (h : D.Reaches ρ H n M) :
    (B.index H).SameFamily (B.index M) ∧
    (B.index H).degree = (B.index M).degree + n * (2 * D.rank ρ) := by
  induction n generalizing M with
  | zero =>
    change H = M at h
    subst M
    exact ⟨by cases B.index H <;> simp [Index.SameFamily], by simp⟩
  | succ n ih =>
    obtain ⟨N,r,s⟩ := h
    obtain ⟨hf,he⟩ := ih r
    have hg := tower.family _ _ _ s
    refine ⟨continuing hf hg,?_⟩
    rw [he,tower.degree _ _ _ s]
    ring

private theorem uniquely {G H M : Index (Quadratic V)} (h : G.SameFamily H)
    (h' : G.SameFamily M) (deg : M.degree = H.degree) : M = H := by
  have same : M.SameFamily H := by
    cases G <;> cases H <;> cases M <;> simp_all [Index.SameFamily]
  cases M <;> cases H <;> simp_all [Index.SameFamily, Index.degree]

end StarJacquetCut

open StarJacquetCut

set_option maxHeartbeats 800000 in
theorem starJacquetCut : StarJacquetCutStatement.{t,v,k,i,g,r,o,w,u,a} := by
  intro V _ _ K B E _ _ W dec D tower cat F base basis L σ ρ d hd hr y hy good same e e' A A' lowered n
  obtain ⟨f,hf,miss⟩ := matchRows (L.label σ.key) (L.label y) hd lowered
  let row : JordanShortening (B.P σ.key).family (B.P y).family (ρ,d) :=
    { length := hd
      label := L.label σ.key
      pos := A.pos
      dim := fun z => (basis z).1.val
      f := f
      missing := miss
      source := related A cat
      target := fun j k => by rw [related A' cat,hf,hf]
      before := size A
      after := fun j => by
        rw [size A' j,hf]
        simp only [shortenLabel]
        split
        · next h => rw [h]
        · rfl }
  let C : TableShortening L σ ρ d := ⟨y,hy,good,row,fun _ => rfl,hf⟩
  have deg : σ.key.G.degree = y.G.degree + n * (2 * D.rank ρ) := by
    rw [← degree A σ.good,← degree A' good,lowered,hr]
    dsimp only [n]
    have hdec : dec = Classical.typeDecidableEq W := Subsingleton.elim _ _
    subst dec
    exact StarJacquetCut.drop hd (fun z => (basis z).1.val) (σ.param L)
  refine ⟨C,rfl,deg,fun M h => ?_⟩
  obtain ⟨fam,dim⟩ := along tower h
  rw [B.group_eq] at fam dim
  apply B.unique
  change _ = B.index (B.P y).group
  rw [B.group_eq]
  exact uniquely same fam (by omega)

end Langlands.Endoscopy.CoTempered
