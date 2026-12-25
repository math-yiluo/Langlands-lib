import Langlands.Endoscopy.CoTempered.MixedColumns

/-! # Identification of the two mixed columns and the diagonal parameter -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open MixedTableScope Finsupp
open scoped Classical
universe t v k i g r o w
namespace MixedColumns
variable {W : Type w} [DecidableEq W]

private theorem oneString (a c : W) (n m : ℕ) :
    count (a,(n : ℤ),1) (initialStrings {(c,m)}) =
    count (a,(n : ℤ)+2,1) (initialStrings {(c,m)}) + count (a,n+1) ({(c,m)} : Multiset (W × ℕ)) := by
  by_cases e : a = c
  · subst c
    induction m using Nat.twoStepInduction with
    | zero => simp [initialStrings]
    | one =>
      simp [initialStrings,Fin.univ_val_map]
      simp only [count_singleton, Prod.mk.injEq, true_and, and_true]
      split_ifs <;> omega
    | more m h _ =>
      simp only [initialStrings_lower,count_cons,count_singleton,Prod.mk.injEq,
        true_and,and_true] at h ⊢
      split_ifs at * <;> omega
  · have z (i : ℤ) : (a,i,1) ∉ initialStrings {(c,m)} := by
      intro hh
      obtain ⟨k,hk⟩ := mem_initialStrings hh
      exact e (Prod.mk.inj (mem_singleton.mp hk)).1
    rw [count_eq_zero_of_notMem (z _),count_eq_zero_of_notMem (z _)]
    simp [e]

private theorem recover (a : W) (n : ℕ) (φ : Multiset (W × ℕ)) :
    count (a,(n : ℤ),1) (initialStrings φ) =
    count (a,(n : ℤ)+2,1) (initialStrings φ) + count (a,n+1) φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [initialStrings]
  | cons p φ ih =>
    rcases p with ⟨c,m⟩
    rw [← singleton_add,initialStrings_add,count_add,count_add,count_add,ih,oneString a c n m]
    omega

private theorem readStrings {φ ψ : Multiset (W × ℕ)} (hφ : ∀ c n, (c,n) ∈ φ → 0 < n)
    (hψ : ∀ c n, (c,n) ∈ ψ → 0 < n) (he : initialStrings φ = initialStrings ψ) : φ = ψ := by
  apply Multiset.ext.mpr
  rintro ⟨a,_|n⟩
  · rw [count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (hφ _ _ h)),
      count_eq_zero_of_notMem (fun h => (Nat.lt_irrefl 0) (hψ _ _ h))]
  · have h := recover a n φ
    rw [he,recover a n ψ] at h
    exact (Nat.add_left_cancel h).symm

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {T : JacquetTable B W}
    {x y X Z : Key K} {E : Fiber T.L x} {F : MixedHead.Family B x y}
    {I : Module.End ℕ (TableIrr B →₀ ℕ)}

private theorem entry (h : Agrees (T := T) E F I) (j : (B.packet x).Occ)
    (π : B.S.Irr (B.P y).group) :
    (↑(I (atom (E.occ j).code) (tableFiber B (B.P y).group π)) : ℂ) =
      ↑((F.standard j).factors π.val) := by
  have e := DFunLike.congr_fun (h j) (tableFiber B (B.P y).group π)
  rw [mapRange_apply,embDomain_apply_self,← mapDomain_apply_of_injective Subtype.val_injective,
    F.factors,mapRange_apply] at e
  exact e

private theorem supportEntry (h : Agrees (T := T) E F I) (j : (B.packet x).Occ)
    (z : TableIrr B) (hz : I (atom (E.occ j).code) z ≠ 0) :
    ∃ π : B.S.Irr (B.P y).group, z = tableFiber B (B.P y).group π ∧
      (F.standard j).factors π.val ≠ 0 := by
  have hn : ((I (atom (E.occ j).code)).mapRange (Nat.cast : ℕ → ℂ) Nat.cast_zero) z ≠ 0 := by
    rw [mapRange_apply]
    exact Nat.cast_ne_zero.mpr hz
  rw [h j] at hn
  have mem : z ∈ Set.range (tableFiber B (B.P y).group) := by
    by_contra bad
    exact hn (embDomain_of_notMem_range _ _ _ bad)
  obtain ⟨π,rfl⟩ := mem
  rw [← Nat.cast_ne_zero (R := ℂ),entry h j,Int.cast_ne_zero] at hz
  exact ⟨π,rfl,hz⟩

private theorem column (h : Agrees (T := T) E F I) (j : (B.packet x).Occ)
    (C : TableIrr B → Prop) (hc : ∀ π : B.S.Irr (B.P y).group,
      (F.standard j).factors π.val ≠ 0 → (B.group y).Tempered π →
      C (tableFiber B (B.P y).group π)) :
    ∃ D : TableIrr B →₀ ℕ, I (atom (E.occ j).code) =
      atom (tableFiber B (B.P y).group (F.quotient j)) + D ∧ Pure C D := by
  let q := tableFiber B (B.P y).group (F.quotient j)
  have once : I (atom (E.occ j).code) q = 1 := by
    apply Nat.cast_injective (R := ℂ)
    dsimp only [q]
    rw [entry h j, F.once,Int.cast_one,Nat.cast_one]
  have le : atom q ≤ I (atom (E.occ j).code) := single_le_iff.mpr once.ge
  obtain ⟨D,hd⟩ := exists_add_of_le le
  refine ⟨D,hd,?_⟩
  intro z hz
  have nz : I (atom (E.occ j).code) z ≠ 0 := by
    rw [hd,Finsupp.add_apply]
    omega
  obtain ⟨π,rfl,hπ⟩ := supportEntry h j z nz
  apply hc π hπ (F.other j π hπ ?_)
  intro e
  subst π
  rw [hd,Finsupp.add_apply,atom,single_eq_same] at once
  change D q ≠ 0 at hz
  omega

variable {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    {Y : InitialBounded.Segment A.spectrum b d} {σ : A.spectrum.Rep}
    {U : Fiber T.L X} {P : MixedHead.Family B X Z} {j : (B.packet x).Occ}

private theorem diagonal (H : Families Y σ E F U P j) (hd : 2 ≤ d)
    (l : (B.packet X).Occ) (hl : (U.occ l).param T.L = σ.val.param T.L + replicate 2 (b,d))
    (π : B.S.Irr (B.P Z).group) (hπ : (P.standard l).factors π.val ≠ 0)
    (ht : (B.group Z).Tempered π) : ∃ ξ : TableOcc B,
      ξ.code = tableFiber B (B.P Z).group π ∧ ξ.param T.L =
      σ.val.param T.L + replicate 3 (b,d) + JacquetBlocks.added b d 1 := by
  obtain ⟨ξ,hξ⟩ := H.covered l π hπ ht
  refine ⟨ξ,hξ,readStrings (H.lengths ξ) ?_ ?_⟩
  · intro c n hn
    rcases mem_add.mp hn with hn | hn
    · rcases mem_add.mp hn with hn | hn
      · exact H.lengths σ.val c n hn
      · have := (Prod.mk.inj (eq_of_mem_replicate hn)).2
        omega
    · unfold JacquetBlocks.added at hn
      split at hn
      · have := (Prod.mk.inj (eq_of_mem_replicate hn)).2
        omega
      · simp at hn
  · have rep : replicate 3 (b,d) = replicate 2 (b,d) + {(b,d)} := by
      rw [show 3 = 2 + 1 from rfl,replicate_add,replicate_one]
    rw [← H.read,hξ,H.weights l π hπ,hl,rep,← add_assoc]
    simp only [initialStrings_add]
    by_cases h : 2 < d
    · simp [JacquetBlocks.added,h]
    · have : d = 2 := by omega
      subst d
      simp [JacquetBlocks.added,initialStrings]

end MixedColumns
open MixedColumns

set_option maxHeartbeats 1800000 in
theorem mixedColumns : MixedColumnsStatement.{t,v,k,i,g,r,o,w} := by
  intro V _ _ K B W _ T A b d Y σ x y X Z E F U P j H hd R place D
  have ind (u : TableIrr B) : ∃ l : (B.packet X).Occ, Y.A (atom σ.val.code) u ≠ 0 →
      u = (U.occ l).code ∧ (U.occ l).param T.L = σ.val.param T.L + replicate 2 (b,d) := by
    by_cases hu : Y.A (atom σ.val.code) u ≠ 0
    · obtain ⟨τ,he,hp,_⟩ := Y.source σ D.bound u hu
      obtain ⟨l,hl⟩ := R.fiber U H.anchor H.mem τ.val τ.property (hp.trans H.extra.symm)
      refine ⟨l,fun _ => ?_⟩
      rw [← hl]
      exact ⟨he.symm,hp⟩
    · exact ⟨H.anchor,fun h => False.elim (hu h)⟩
  choose l hl using ind
  let head := fun u => tableFiber B (B.P Z).group (P.quotient (l u))
  refine ⟨⟨D.bound,D.split,D.opposite,D.exchange,?_,D.unitary,D.inner,D.N,D.reciprocity,
    D.negative,head,?_,?_,?_⟩⟩
  · rw [H.stripped]
    exact column H.base j temp (fun _ _ ht => ht)
  · intro u v hu hv eq
    have e := P.distinct ((tableFiber B (B.P Z).group).injective eq)
    exact (hl u hu).1.trans ((congrArg (fun a => (U.occ a).code) e).trans (hl v hv).1.symm)
  · intro u hu v hv
    rw [(hl u hu).1] at hv
    obtain ⟨π,rfl,_⟩ := supportEntry H.higher (l u) v hv
    apply place (B.P y).group _ hd H.pos
    · rw [B.group_eq]
      exact H.nonzero
    · change (B.index (B.P y).group).SameFamily (B.index (B.P Z).group)
      rw [B.group_eq,B.group_eq]
      exact H.family
    · change (B.index (B.P Z).group).degree = (B.index (B.P y).group).degree + 2 * d * H.rank
      rw [B.group_eq,B.group_eq]
      exact H.degree
  · intro u hu
    refine ⟨P.positive (l u),?_⟩
    have eq := (hl u hu).1
    have h := column H.higher (l u) (fun z => ∃ ξ : TableOcc B,
      ξ.code = z ∧ ξ.param T.L = σ.val.param T.L + replicate 3 (b,d) + JacquetBlocks.added b d 1)
      (diagonal H hd (l u) (hl u hu).2)
    rw [← eq] at h
    exact h

end Langlands.Endoscopy.CoTempered
