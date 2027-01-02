import Langlands.Representation.Homological.FlagBoundary

/-! # Prism and normalization for ordered flags -/

noncomputable section

namespace Langlands.SmoothRep.Flag

open Finsupp

universe u v
variable {α : Type u} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Change vertices without changing the coefficients. -/
def move (f : α → α) : Chain α V →ₗ[ℂ] Chain α V := push (List.map f) LinearMap.id

variable (f g : α → α)

@[simp] theorem move_single (l : List α) (v : V) :
    move f (single l v) = single (l.map f) v := by simp [move]

theorem move_cone (x : α) (z : Chain α V) :
    move f (cone x z) = cone (f x) (move f z) := push_cone _ _ _ _

theorem d_move (z : Chain α V) : d (move f z) = move f (d z) := d_push _ _ _

def prismTerms : List α → V →ₗ[ℂ] Chain α V
  | [] => 0
  | x :: l => (cone (f x)).comp ((lsingle ((x :: l).map g)) - prismTerms l)

/-- Sum over the vertex at which we change from `f` to `g`. -/
def prism : Chain α V →ₗ[ℂ] Chain α V := lsum ℂ (prismTerms f g)

@[simp] theorem prism_nil (v : V) : prism f g (single [] v) = 0 := by
  rw [prism, lsum_single, prismTerms]; rfl

theorem prism_cons (x : α) (l : List α) (v : V) :
    prism f g (single (x :: l) v) =
      cone (f x) (move g (single (x :: l) v) - prism f g (single l v)) := by
  rw [move_single, prism, lsum_single, lsum_single, prismTerms]; rfl

theorem prism_cone (x : α) (z : Chain α V) :
    prism f g (cone x z) = cone (f x) (move g (cone x z) - prism f g z) := by
  induction z using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add, h, k, map_sub]; abel
  | single _ _ => rw [cone_single, prism_cons]

theorem d_prism (z : Chain α V) :
    d (prism f g z) + prism f g (d z) = move g z - move f z := by
  induction z using induction_linear with
  | zero => simp
  | add _ _ h k => simp only [map_add]; rw [add_add_add_comm, h, k]; abel
  | single l v =>
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [← cone_single, prism_cone, d_cone, map_sub, d_move, d_cone, map_sub (prism f g),
        prism_cone, move_cone f]
      rw [show move f (single l v) = move g (single l v) -
        (d (prism f g (single l v)) + prism f g (d (single l v))) by rw [ih]; abel]
      simp only [map_sub, map_add]
      abel

variable {R : α → α → Prop}

theorem on_prism_single (hf : ∀ x y, R x y → R (f x) (f y))
    (hg : ∀ x y, R x y → R (g x) (g y)) (hfg : ∀ x y, R x y → R (f x) (g y))
    (hdiag : ∀ x, R (f x) (g x)) (l : List α) (hl : l.Pairwise R) (v : V) :
    On (fun m => m.Pairwise R ∧ m.length = l.length + 1 ∧
      ∀ y ∈ m, ∃ x ∈ l, y = f x ∨ y = g x) (prism f g (single l v)) := by
  induction l with
  | nil => rw [prism_nil]; exact on_zero
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hl
    rw [prism_cons, map_sub, move_single, cone_single]
    apply On.sub
    · apply on_single
      refine ⟨List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mpr
        ((List.pairwise_cons.mpr ⟨hx, hl⟩).imp (fun h => hg _ _ h))⟩, by simp, ?_⟩
      · intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hdiag _
        · exact hfg _ _ (hx a ha)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, .inl rfl⟩
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact ⟨a, ha, .inr rfl⟩
    · refine (ih hl).cone ?_
      rintro m ⟨hm, hlen, hmem⟩
      refine ⟨List.pairwise_cons.mpr ⟨?_, hm⟩, by simp [hlen], ?_⟩
      · intro y hy
        obtain ⟨a, ha, rfl | rfl⟩ := hmem y hy
        · exact hf _ _ (hx a ha)
        · exact hfg _ _ (hx a ha)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨x, List.mem_cons_self, .inl rfl⟩
        obtain ⟨a, ha, e⟩ := hmem y hy
        exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

variable {n : ℕ} {c : Chain α V}

def Weak (R : α → α → Prop) (n : ℕ) (l : List α) := l.Pairwise R ∧ l.length = n

def Strict (R : α → α → Prop) (n : ℕ) (l : List α) := Weak R n l ∧ l.Nodup

theorem On.prism (hf : ∀ x y, R x y → R (f x) (f y))
    (hg : ∀ x y, R x y → R (g x) (g y)) (hfg : ∀ x y, R x y → R (f x) (g y))
    (hdiag : ∀ x, R (f x) (g x)) (h : On (Weak R n) c) :
    On (Weak R (n + 1)) (Flag.prism f g c) := by
  refine h.induction (motive := fun z => On (Weak R (n + 1)) (Flag.prism f g z)) ?_ ?_ ?_
  · rw [map_zero]; exact on_zero
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro l hl v
    exact (on_prism_single f g hf hg hfg hdiag l hl.1 v).mono fun _ hm =>
      ⟨hm.1, hm.2.1.trans (congrArg Nat.succ hl.2)⟩

theorem On.strict_d (h : On (Strict R (n + 1)) c) : On (Strict R n) (d c) := by
  refine h.boundary ?_
  exact fun _ hl _ hs he => ⟨⟨hl.1.1.sublist hs, Nat.succ.inj (he.trans hl.1.2)⟩,
    hl.2.sublist hs⟩

open scoped Classical in
/-- Project away the lists with repeated vertices. -/
def regular : Chain α V →ₗ[ℂ] Chain α V :=
  lsum ℂ fun l => if l.Nodup then lsingle l else 0

theorem regular_good {l : List α} (hl : l.Nodup) (v : V) :
    regular (single l v) = single l v := by rw [regular, lsum_single, ite_eq_left hl]; rfl

theorem regular_bad {l : List α} (hl : ¬l.Nodup) (v : V) :
    regular (single l v) = 0 := by rw [regular, lsum_single, ite_eq_right hl]; rfl

theorem On.regular_eq (h : On (Strict R n) c) : regular c = c := by
  refine h.induction (motive := fun z => regular z = z) (map_zero _) ?_ ?_
  · intro x y hx hy; rw [map_add, hx, hy]
  · exact fun _ hl => regular_good hl.2

theorem On.regular_zero (h : On (fun l => ¬l.Nodup) c) : regular c = 0 := by
  refine h.induction (motive := fun z => regular z = 0) (map_zero _) ?_ ?_
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]
  · exact fun _ hl => regular_bad hl

theorem On.regular_strict (h : On (Weak R n) c) : On (Strict R n) (regular c) := by
  refine h.induction (motive := fun z => On (Strict R n) (regular z)) ?_ ?_ ?_
  · rw [map_zero]; exact on_zero
  · intro x y hx hy; rw [map_add]; exact hx.add hy
  · intro l hl v
    by_cases h : l.Nodup
    · rw [regular_good h]; exact on_single ⟨hl, h⟩ _
    · rw [regular_bad h]; exact on_zero

variable [PartialOrder α]

theorem degenerate_faces {l : List α} (hs : l.Pairwise (· ≤ ·)) (hl : ¬l.Nodup) (v : V) :
    On (fun m => ¬m.Nodup) (d (single l v)) := by
  induction l with
  | nil => simp at hl
  | cons x l ih =>
    obtain ⟨hx, hs⟩ := List.pairwise_cons.mp hs
    by_cases hn : l.Nodup
    · have hxl : x ∈ l := by simpa [List.nodup_cons, hn] using hl
      cases l with
      | nil => simp at hxl
      | cons y l =>
        have e : x = y := le_antisymm (hx y List.mem_cons_self) (by
          rcases List.mem_cons.mp hxl with rfl | h
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs).1 _ h)
        subst y
        rw [d_cons, d_cons, map_sub, cone_single, sub_sub_cancel]
        generalize d (single l v) = z
        induction z using induction_linear with
        | zero => rw [map_zero, map_zero]; exact on_zero
        | add _ _ h k => rw [map_add, map_add]; exact h.add k
        | single _ _ => rw [cone_single, cone_single]; apply on_single; simp
    · rw [d_cons]
      exact (on_single (P := fun m => ¬m.Nodup) hn v).sub
        ((ih hs hn).cone fun _ h h' => h (List.nodup_cons.mp h').2)

theorem On.d_regular (hr : ∀ x y, R x y → x ≤ y) (h : On (Weak R (n + 1)) c) :
    d (regular c) = regular (d c) := by
  refine h.induction (motive := fun z => d (regular z) = regular (d z)) (by simp) ?_ ?_
  · intro x y hx hy; simp only [map_add, hx, hy]
  · intro l hl v
    by_cases hn : l.Nodup
    · rw [regular_good hn]
      exact (on_single (P := Strict R (n + 1)) ⟨hl, hn⟩ v).strict_d.regular_eq.symm
    · rw [regular_bad hn, map_zero]
      exact (degenerate_faces (hl.1.imp (fun h => hr _ _ h)) hn v).regular_zero.symm

end Langlands.SmoothRep.Flag
