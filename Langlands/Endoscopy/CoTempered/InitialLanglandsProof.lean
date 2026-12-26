import Langlands.Endoscopy.CoTempered.InitialLanglands

/-! # Construction of the initial Jacquet operators -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Finsupp
open scoped Classical
universe g r i o w t v k l
variable {W : Type w} {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
  {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {f : Λ → W}

namespace InitialLanglands
variable (C : Comparison S f B)

include C in
theorem compare {q x y : TableIrr B} {m n : HalfMultisegment Λ}
    (hx : Standard S q m x) (hy : Standard S q n y) : m = n ∧ x = y := by
  obtain ⟨G,a⟩ := x
  obtain ⟨H,b⟩ := y
  have h : G = H := C.index q _ _ _ _ hx hy
  subst H
  obtain ⟨rfl,rfl⟩ := C.unique q.1 G q.2 m n a b hx hy
  exact ⟨rfl,rfl⟩

variable (S) (z : TableOcc B)

def select (q : TableIrr B) : HalfMultisegment Λ × TableOcc B :=
  if h : Supported S q then (h.choose,h.choose_spec.choose) else (0,z)

theorem selected {q : TableIrr B} (hq : Supported S q) :
    Standard S q (select S z q).1 (select S z q).2.code := by
  rw [select,dite_eq_left hq]
  exact hq.choose_spec.choose_spec

variable {S}
include C in
theorem read {q x : TableIrr B} {m : HalfMultisegment Λ} (hq : Supported S q)
    (hx : Standard S q m x) :
    (select S z q).1.map (recordSegment f) = m.map (recordSegment f) ∧
      (select S z q).2.code = x := by
  obtain ⟨e,h⟩ := compare C (selected S z hq) hx
  exact ⟨congrArg _ e,h⟩

include C in
theorem reflect_list {q : TableIrr B} {H : LocalGroup.{g}} {m : HalfMultisegment Λ}
    (L : S.Induced (B.Y.group q.1) H (S.opposite m)) :
    (List.ofFn (reflect S f ∘ L.seg) : Multiset _) = m.map (recordSegment f) := by
  rw [← Fin.univ_val_map, ← Multiset.map_map, L.enum, StandardModules.opposite,Multiset.map_map]
  apply congrArg (fun g => m.map g)
  funext s
  simp [reflect, recordSegment, C.twice]

include C in
theorem list_of_standard {q : TableIrr B} {m : HalfMultisegment Λ} {x : TableOcc B}
    (hx : Standard S q m x.code) :
    ∃ xs : List (W × ℤ × ℕ), (xs : Multiset _) = m.map (recordSegment f) ∧
      xs.Pairwise (fun s t => t.2.1 ≤ s.2.1) ∧
      Listed S f q xs (H := B.Y.group x.code.1) x.code.2 := by
  obtain ⟨L,hL,e⟩ := C.sub q m x hx
  exact ⟨_,reflect_list C (q := q) L,List.pairwise_ofFn.mpr (fun _ _ h => neg_le_neg (hL h.le)),
    m,L,rfl,e⟩

include C in
theorem standard_of_list {q : TableIrr B} {xs : List (W × ℤ × ℕ)} {x : TableOcc B}
    (hp : ∀ s ∈ xs, 0 < s.2.1) (hs : xs.Pairwise (fun s t => t.2.1 ≤ s.2.1))
    (he : Listed S f q xs (H := B.Y.group x.code.1) x.code.2) :
    ∃ m, Standard S q m x.code ∧ (xs : Multiset _) = m.map (recordSegment f) := by
  obtain ⟨m,L,rfl,e⟩ := he
  have heq := reflect_list C (q := q) L
  refine ⟨m,C.ag q m x ?_ ⟨L,?_,e⟩,heq⟩
  · intro s h
    apply hp (recordSegment f s)
    rw [← Multiset.mem_coe,heq]
    exact Multiset.mem_map.mpr ⟨_,h,rfl⟩
  · intro i j h
    rcases h.eq_or_lt with rfl|hl
    · exact le_rfl
    exact neg_le_neg_iff.mp (show -(L.seg j).mid ≤ -(L.seg i).mid from
      List.pairwise_ofFn.mp hs hl)

theorem insert_map {b : W} {y : ℕ} {m n : HalfMultisegment Λ}
    (he : Insert f b y m n) (hp : m.Positive) : n.Positive ∧
    n.map (recordSegment f) = m.map (recordSegment f) + initialSegment b y := by
  unfold Insert at he
  split at he
  · rename_i hy
    obtain ⟨ρ,hρ,rfl⟩ := he
    constructor
    · intro s h
      rcases Multiset.mem_cons.mp h with rfl|h
      · change 0 < (y : ℤ)
        omega
      exact hp s h
    · rw [add_comm _ (initialSegment b y),initialSegment,if_pos hy,Multiset.singleton_add,Multiset.map_cons]
      simp [recordSegment,hρ]
  · rename_i hy
    rw [he]
    exact ⟨hp,by simp [initialSegment,hy]⟩
variable {N : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}
    {I : W → Module.End ℕ (TableIrr B →₀ ℕ)} {A : Equiv.Perm (TableIrr B)}

/-- Forget the residual representation, keeping the actual ordered embedding. -/
def pull (S : StandardModules.{g,r,l} Λ) (f : Λ → W) (q : TableIrr B) (xs : List (W × ℤ × ℕ)) : Prop :=
  ∃ (H : LocalGroup.{g}) (τ : H.Irr.{g,r}), Listed S f q xs τ

theorem half (M : Moves S f N) : HalfPull N (pull S f) := by
  constructor
  · rintro q l r b c y d hd hy ⟨H,τ,h⟩
    exact ⟨H,τ,M.swap q H τ l r b c y d hd hy h⟩
  · rintro q l b d hd ⟨H,τ,h⟩
    obtain ⟨p,hp,e⟩ := M.remove q H τ l b d hd h
    exact ⟨p,hp,H,τ,e⟩

private theorem point (b : W) (k : ℕ) : halfPoint b (2*k+1) = initialPoint b k := by
  simp [halfPoint,initialPoint]

/-- Extend the relation to the whole ambient type by an empty list on unsupported classes. -/
def relation (S : StandardModules.{g,r,l} Λ) (f : Λ → W) (z : TableOcc B)
    (q : TableIrr B) (xs : List (W × ℤ × ℕ)) (x : TableOcc B) : Prop :=
  Listed S f q xs (H := B.Y.group x.code.1) x.code.2 ∨ (¬Supported S q ∧ xs = [] ∧ x = z)

include C in
theorem opposite [DecidableEq W] (T : JacquetTable B W) (M : Moves S f N) :
    InitialOpposite N (fun q => (select S z q).2)
      (fun q => (select S z q).1.map (recordSegment f)) (relation S f z) := by
  constructor
  · intro q
    by_cases hq : Supported S q
    · obtain ⟨xs,e,hs,he⟩ := list_of_standard C (x := (select S z q).2) (selected S z hq)
      exact ⟨xs,e,hs,Or.inl he⟩
    · rw [select,dite_eq_right hq]
      exact ⟨[],rfl,List.Pairwise.nil,Or.inr ⟨hq,rfl,rfl⟩⟩
  · rintro q xs x hp hs (he|⟨hq,rfl,rfl⟩)
    · obtain ⟨m,hm,e⟩ := standard_of_list C (x := x) hp hs he
      obtain ⟨e',h⟩ := read C z ⟨m,x,hm⟩ hm
      exact ⟨e'.trans e.symm,T.code h⟩
    · rw [select,dite_eq_right hq]
      exact ⟨rfl,rfl⟩
  · rintro q x l r b c y k hk hy (he|⟨_,e,_⟩)
    · rw [← point] at he ⊢
      exact Or.inl (M.swap q _ _ l r b c y (2*k+1) (by omega) (by omega) he)
    · simp at e
  · rintro q x l b k hk (he|⟨_,e,_⟩)
    · rw [← point] at he
      obtain ⟨p,hp,he'⟩ := M.remove q _ _ l b (2*k+1) (by omega) he
      exact ⟨p,hp,Or.inl he'⟩
    · cases e

variable [dec : DecidableEq W] {T : JacquetTable B W} (D : InitialDualModels S f T A N I)
include C D in
theorem standard_step :
    InitialStandardStep T.system T.spectrum.code A N I (fun q => (select S z q).2)
      (fun q => (select S z q).1.map (recordSegment f)) := by
  have hd : dec = Classical.typeDecidableEq W := Subsingleton.elim _ _
  subst dec
  refine ⟨?_,D.fixed,?_⟩
  · intro x
    obtain ⟨e,h⟩ := read C z ⟨0,x,C.trivial x⟩ (C.trivial x)
    exact ⟨T.code h,e.trans (by simp)⟩
  · intro σ τ b k y n m hσ hτ h1 ho hcount hn hm hz ha
    have h := selected S z (D.supported τ)
    obtain ⟨m',t',hin,he,hi⟩ := D.rebuild σ τ b k y n m hσ hτ h1 ho hcount hn hm hz ha
      _ (select S z (A (TableOcc.code τ))).2 h
    obtain ⟨hp,hs⟩ := insert_map hin h.1
    obtain ⟨e,hx⟩ := read C z (D.supported σ) (C.ag _ _ t' hp he)
    refine ⟨e.trans hs,?_⟩
    rw [← hx] at hi
    exact hi

end InitialLanglands
open InitialLanglands

theorem initialLanglands : InitialLanglandsStatement.{g,r,i,o,w,t,v,k,l} := by
  intro W _ V _ _ K B Λ S f T A N I z C D
  obtain ⟨z⟩ := z
  let O : InitialOperators T := ⟨A,N,I,fun q => (select S z q).2,
    fun q => (select S z q).1.map (recordSegment f),standard_step C z D,D.multiplicity⟩
  refine ⟨O,rfl,rfl,rfl,?_,?_⟩
  · intro x m y i _ hs
    exact read C z (D.supported x) (x := ⟨(B.P y).group,(B.packet y).label i⟩) hs
  · intro M
    refine ⟨⟨_,opposite C z T M⟩,?_⟩
    intro q hq
    refine ⟨_,half M,?_⟩
    intro m H K π τ L e h hL hh
    subst H
    have hπ := eq_of_heq h
    subst π
    exact ⟨K,τ,hq _ _ _ L hL hh⟩

end Langlands.Endoscopy.CoTempered
