import Langlands.Endoscopy.TwistedAubert.WeylRows
import Langlands.Endoscopy.TwistedAubert.PlacementCuts

/-! # Assigning paired and unpaired columns to reflected rows -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Finset
open scoped Classical
variable {n r m : ℕ} {B C : BlockShape n} {P : PairSizes n r}
  {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin C.length)}

abbrev Row (m : ℕ) := Option (Fin m × Bool)

def Row.flip : Row m → Row m
  | none => none
  | some (j,b) => some (j,!b)

@[simp] theorem Row.flip_flip (a : Row m) : Row.flip (Row.flip a) = a := by
  cases a with
  | none => rfl
  | some p => simp [Row.flip]

/-- Coordinates on the two-element and singleton orbits of the column permutation. -/
structure ColumnOrbits (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) (P : PairSizes n r) where
  t : ℕ
  index : ((Fin r × Bool) ⊕ Fin t) ≃ Fin B.length
  pair : ∀ i b, σ (index (.inl (i,b))) = index (.inl (i,!b))
  fixed : ∀ a, σ (index (.inr a)) = index (.inr a)
  size : ∀ i b, B.size (index (.inl (i,b))) = P.dim i

/-- Row labels count pairs from the outside in. The middle label can be absent. -/
structure RowOrbits (C : BlockShape n) (τ : Equiv.Perm (Fin C.length)) (m : ℕ) where
  index : Fin C.length ↪ Row m
  pair : ∀ j b, ∃ a, index a = some (j,b)
  reflect : ∀ a, index (τ a) = Row.flip (index a)
  size : ∀ a, C.size (τ a) = C.size a

namespace RowOrbits

variable (D : RowOrbits C τ m)

def mass {A : BlockShape n} (f : Fin A.length → Row m) (y : Row m) : ℕ :=
  ∑ i, if f i = y then A.size i else 0

theorem total {A : BlockShape n} (f : Fin A.length → Row m) :
    ∑ y, mass (A := A) f y = n := by
  unfold mass
  rw [sum_comm]
  simpa using A.sum_eq

theorem mass_index (j : Fin C.length) : mass (A := C) D.index (D.index j) = C.size j := by
  simp [mass,D.index.injective.eq_iff]

theorem mass_pos (j : Fin m) (b : Bool) : 0 < mass (A := C) D.index (some (j,b)) := by
  obtain ⟨a,ha⟩ := D.pair j b
  rw [← ha,D.mass_index]
  exact C.positive a

theorem mass_flip (j : Fin m) (b : Bool) :
    mass (A := C) D.index (some (j,!b)) = mass (A := C) D.index (some (j,b)) := by
  obtain ⟨a,ha⟩ := D.pair j b
  have hb := D.reflect a
  rw [ha] at hb
  change D.index (τ a) = some (j,!b) at hb
  rw [← hb,← ha,D.mass_index,D.mass_index,D.size]

theorem mass_comp (x : RowAssignment B C) (y : Row m) :
    mass (A := B) (D.index ∘ x.val) y = mass (A := C) D.index y := by
  by_cases h : ∃ j, D.index j = y
  · obtain ⟨j,rfl⟩ := h
    rw [D.mass_index]
    simpa [mass,D.index.injective.eq_iff] using x.property j
  · push Not at h
    simp [mass,h]

theorem realize (f : Fin B.length → Row m)
    (h : ∀ y, mass (A := B) f y = mass (A := C) D.index y) :
    ∃ x : RowAssignment B C, D.index ∘ x.val = f := by
  have he (i : Fin B.length) : ∃ j, D.index j = f i := by
    by_contra! hg
    have hz : mass (A := C) D.index (f i) = 0 := by simp [mass,hg]
    rw [← h] at hz
    have hp : 0 < mass (A := B) f (f i) :=
      sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ _,by simp [B.positive i]⟩
    exact hp.ne' hz
  choose g hg using he
  refine ⟨⟨g,fun j => ?_⟩,funext hg⟩
  have eq := h (D.index j)
  rw [D.mass_index] at eq
  simpa only [mass,← hg,D.index.injective.eq_iff] using eq

end RowOrbits

namespace ColumnOrbits
variable (L : ColumnOrbits B σ P) (D : RowOrbits C τ m)

def extend (f : Fin r → Row m) (a : Fin B.length) : Row m :=
  match L.index.symm a with
  | .inl (i,true) => f i
  | .inl (i,false) => Row.flip (f i)
  | .inr _ => none

theorem extend_pair (f : Fin r → Row m) (i : Fin r) :
    L.extend f (L.index (.inl (i,true))) = f i := by simp [extend]

theorem extend_flip (f : Fin r → Row m) (a : Fin B.length) :
    L.extend f (σ a) = Row.flip (L.extend f a) := by
  obtain ⟨(⟨i,b⟩|j),rfl⟩ := L.index.surjective a
  · cases b <;> simp [L.pair,extend]
  · simp [L.fixed,extend,Row.flip]

theorem unique (g : Fin B.length → Row m) (h : ∀ i, g (σ i) = Row.flip (g i)) :
    L.extend (fun i => g (L.index (.inl (i,true)))) = g := by
  funext a
  obtain ⟨(⟨i,b⟩|j),rfl⟩ := L.index.surjective a
  · cases b
    · simpa [extend,L.pair] using (h (L.index (.inl (i,true)))).symm
    · exact L.extend_pair _ _
  · have he := h (L.index (.inr j))
    rw [L.fixed] at he
    simp only [extend,Equiv.symm_apply_apply]
    cases h' : g (L.index (.inr j)) with
    | none => rfl
    | some t =>
      obtain ⟨i,b⟩ := t
      rw [h'] at he
      cases b <;> simp [Row.flip] at he

theorem mass_pair (f : Fin r → Row m) (j : Fin m) (b : Bool) :
    RowOrbits.mass (A := B) (L.extend f) (some (j,b)) =
      ∑ i, if ∃ c, f i = some (j,c) then P.dim i else 0 := by
  unfold RowOrbits.mass
  rw [← Equiv.sum_comp L.index, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hz (a : Fin L.t) : L.extend f (L.index (.inr a)) = none := by simp [extend]
  simp only [hz,reduceCtorEq,ite_false,sum_const_zero,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  cases he : f i with
  | none => simp [extend,he,Row.flip]
  | some t =>
    obtain ⟨k,c⟩ := t
    by_cases hk : k = j <;> cases b <;> cases c <;> simp [extend,he,Row.flip,L.size,hk]

abbrev Equivariant (B C : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin C.length)) :=
  {x : RowAssignment B C // ∀ i, x.val (σ i) = τ (x.val i)}

/-- The prescribed weight on one side of each noncentral pair of rows. -/
def Balanced (D : RowOrbits C τ m) (P : PairSizes n r) (x : Placement r m) : Prop :=
  ∀ j, (∑ i, if ∃ b, x.val i = some (j,b) then P.dim i else 0) =
    RowOrbits.mass (A := C) D.index (some (j,true))

theorem masses (x : Placement r m) (h : Balanced D P x) (y : Row m) :
    RowOrbits.mass (A := B) (L.extend x.val) y = RowOrbits.mass (A := C) D.index y := by
  have he (t : Fin m × Bool) : RowOrbits.mass (A := B) (L.extend x.val) (some t) =
      RowOrbits.mass (A := C) D.index (some t) := by
    obtain ⟨j,b⟩ := t
    rw [L.mass_pair,h j]
    cases b
    · exact D.mass_flip j false
    · rfl
  cases y with
  | some t => exact he t
  | none =>
    have htot := (RowOrbits.total (A := B) (L.extend x.val)).trans
      (RowOrbits.total (A := C) D.index).symm
    rw [Fintype.sum_option,Fintype.sum_option] at htot
    simp only [he] at htot
    exact Nat.add_right_cancel htot

def read (x : Equivariant B C σ τ) (i : Fin r) : Row m :=
  D.index (x.val.val (L.index (.inl (i,true))))

theorem extend_read (x : Equivariant B C σ τ) :
    L.extend (L.read D x) = D.index ∘ x.val.val :=
  L.unique (D.index ∘ x.val.val) fun i => by
    simp only [Function.comp_apply,x.property,D.reflect]

theorem read_size (x : Equivariant B C σ τ) (j : Fin m) :
    (∑ i, if ∃ b, L.read D x i = some (j,b) then P.dim i else 0) =
      RowOrbits.mass (A := C) D.index (some (j,true)) := by
  rw [← L.mass_pair _ j true,L.extend_read,D.mass_comp]

def placement (x : Equivariant B C σ τ) : {x : Placement r m // Balanced D P x} := by
  refine ⟨⟨L.read D x,fun j => ?_⟩,L.read_size D x⟩
  by_contra! h
  have hp := D.mass_pos j true
  rw [← L.read_size D x] at hp
  simp [h] at hp

theorem placement_bijective : Function.Bijective (L.placement D) := by
  constructor
  · intro x y h
    have he : L.read D x = L.read D y := congrArg (fun z => z.val.val) h
    have hc := congrArg L.extend he
    rw [L.extend_read,L.extend_read] at hc
    exact Subtype.ext (Subtype.ext (funext fun i => D.index.injective (congrFun hc i)))
  · rintro ⟨x,h⟩
    obtain ⟨g,hg⟩ := D.realize (B := B) (L.extend x.val) (L.masses D x h)
    have hs (i) : g.val (σ i) = τ (g.val i) := by
      apply D.index.injective
      rw [D.reflect]
      exact (congrFun hg _).trans ((L.extend_flip _ i).trans
        (congrArg Row.flip (congrFun hg i).symm))
    exact ⟨⟨g,hs⟩,Subtype.ext (Subtype.ext (funext fun i =>
      (congrFun hg _).trans (L.extend_pair x.val i)))⟩

/-- The middle row sum is forced by the total size, including when it is zero. -/
def placements : Equivariant B C σ τ ≃ {x : Placement r m // Balanced D P x} :=
  Equiv.ofBijective _ (L.placement_bijective D)

open Geometric

def fixedPlacements (u v : Equiv.Perm (Fin n))
    (hu : ∀ a, blockIndex B (u a) = σ (blockIndex B a))
    (hv : ∀ a, blockIndex C (v a) = τ (blockIndex C a)) :
    {w : WholeCell B C // weylDoubleCoset B C w.val =
      DoubleCoset.mk (blockWeyl C) (blockWeyl B) (v * w.val.val * u⁻¹)} ≃
    {x : Placement r m // Balanced D P x} :=
  (RowAssignment.fixedCells u v σ τ hu hv).symm.trans (L.placements D)

end ColumnOrbits
end Langlands.Endoscopy.TwistedAubert
