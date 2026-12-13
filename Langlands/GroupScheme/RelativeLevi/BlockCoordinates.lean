import Langlands.GroupScheme.Dynamic.GeneralLinear
import Mathlib.Data.Nat.Pairing

/-! # Matrix coordinates for general linear blocks with scalar factors -/

set_option autoImplicit false
noncomputable section

namespace Langlands.GroupScheme.BlockCoordinates

open Matrix Langlands.GroupScheme.GeneralLinear

variable {J : Type} [Fintype J] [DecidableEq J] {n : ℕ} {A : Type*} [CommRing A]

/-- One scalar slot for each matrix slot. -/
abbrev Index (J : Type) (n : ℕ) := (Fin n × J) ⊕ J

/-- The selected matrix components and the scalar components. -/
abbrev Data (J : Type) (n : ℕ) (A : Type*) := (J → Matrix (Fin n) (Fin n) A) × (J → A)

/-- Put the matrices and the scalars on disjoint diagonal blocks. -/
def combine : Data J n A →* Matrix (Index J n) (Index J n) A where
  toFun x := fromBlocks (blockDiagonal x.1) 0 0 (diagonal x.2)
  map_one' := by
    change fromBlocks (blockDiagonal (1 : J → Matrix (Fin n) (Fin n) A)) 0 0
      (diagonal (fun _ : J => (1 : A))) = 1
    rw [blockDiagonal_one, diagonal_one, fromBlocks_one]
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, zero_add, add_zero, diagonal_mul_diagonal']
    rw [← blockDiagonal_mul]
    rfl

@[simp] theorem combine_block (x : Data J n A) (a : J) (i j : Fin n) :
    combine x (.inl (i,a)) (.inl (j,a)) = x.1 a i j := blockDiagonal_apply_eq _ _ _ _

@[simp] theorem combine_scalar (x : Data J n A) (a : J) :
    combine x (.inr a) (.inr a) = x.2 a := diagonal_apply_eq _ _

/-- Extract the matrix and scalar blocks. -/
def extract (X : Matrix (Index J n) (Index J n) A) : Data J n A :=
  (fun a => Matrix.of fun i j => X (.inl (i,a)) (.inl (j,a)), fun a => X (.inr a) (.inr a))

@[simp] theorem extract_combine (x : Data J n A) : extract (combine x) = x := by
  apply Prod.ext
  · funext a
    exact Matrix.ext fun i j => combine_block x a i j
  · exact funext (combine_scalar x)

theorem combine_injective : Function.Injective (combine (J := J) (n := n) (A := A)) :=
  Function.LeftInverse.injective extract_combine

theorem combine_map {C : Type*} [CommRing C] (f : A →+* C) (x : Data J n A) :
    (combine x).map f = combine ((fun a => (x.1 a).map f), f ∘ x.2) := by
  ext (⟨i,a⟩ | a) (⟨j,b⟩ | b) <;>
    simp [combine, blockDiagonal_apply, diagonal_apply, apply_ite f]

private def code (a : J) := ((Fintype.equivFin J) a).val

omit [DecidableEq J] in
private theorem code_eq (a b : J) : code a = code b ↔ a = b :=
  (Fin.val_injective.comp (Fintype.equivFin J).injective).eq_iff

/-- Equal labels merge entries within one matrix factor. Positive weights are
reserved for the scalar factors. -/
def weight (d : J → Fin n → ℕ) : Index J n → ℤ
  | .inl (i,a) => -(Nat.pair (code a) (d a i) : ℤ)
  | .inr a => (code a : ℤ) + 1

/-- Decreasing weights on each matrix give upper triangular support. -/
abbrev regular (J : Type) [Fintype J] (n : ℕ) := weight (J := J) (n := n) (fun _ i => i.val)

omit [DecidableEq J] in
theorem regular_injective : Function.Injective (regular J n) := by
  rintro (⟨i,a⟩ | a) (⟨j,b⟩ | b) h <;>
    simp [regular, weight, Nat.pair_eq_pair, code_eq, Fin.val_inj] at h ⊢
  · exact h.symm
  · omega
  · omega
  · exact h

omit [DecidableEq J] in
theorem regular_lt (a : J) (i j : Fin n) :
    regular J n (.inl (i,a)) < regular J n (.inl (j,a)) ↔ j < i := by
  simp only [regular, weight, neg_lt_neg_iff, Nat.cast_lt]
  exact (show StrictMono (Nat.pair (code a)) from fun _ _ h => Nat.pair_lt_pair_right _ h).lt_iff_lt

variable (d : J → Fin n → ℕ)

def Supported (x : Data J n A) : Prop := ∀ a i j, d a i ≠ d a j → x.1 a i j = 0

theorem weight_condition (X : Matrix (Index J n) (Index J n) A) :
    (∀ i j, weight d i ≠ weight d j → X i j = 0) ↔
      combine (extract X) = X ∧ Supported d (extract X) := by
  constructor
  · intro h
    constructor
    · ext (⟨i,a⟩ | a) (⟨j,b⟩ | b)
      · by_cases hab : a = b
        · subst b; exact combine_block (extract X) _ _ _
        · rw [h _ _ (by simp [weight, Nat.pair_eq_pair, code_eq, hab])]
          exact blockDiagonal_apply_ne _ _ _ hab
      · exact (h _ _ (by simp only [weight]; omega)).symm
      · exact (h _ _ (by simp only [weight]; omega)).symm
      · by_cases hab : a = b
        · subst b; exact combine_scalar (extract X) _
        · rw [h _ _ (by simp [weight, code_eq, hab])]
          exact diagonal_apply_ne _ hab
    · intro a i j hij
      exact h (.inl (i,a)) (.inl (j,a)) (by simp [weight, Nat.pair_eq_pair, hij])
  · rintro ⟨he,hs⟩ i j hij
    rw [← he]
    rcases i with ⟨i,a⟩ | a <;> rcases j with ⟨j,b⟩ | b
    · by_cases hab : a = b
      · subst b
        rw [combine_block]
        exact hs _ _ _ (fun h => hij (by simp [weight, h]))
      · exact blockDiagonal_apply_ne _ _ _ hab
    · rfl
    · rfl
    · exact diagonal_apply_ne _ (fun h => hij (congrArg _ (congrArg Sum.inr h)))

theorem weight_combine (x : Data J n A) :
    (∀ i j, weight d i ≠ weight d j → combine x i j = 0) ↔ Supported d x := by
  rw [weight_condition, extract_combine, and_iff_right rfl]

theorem exists_of_mem_levi (g : GL (Index J n) A) (hg : g ∈ blockLeviSubgroup A (weight d)) :
    ∃ x : (Data J n A)ˣ, Supported d x.val ∧ Supported d x.inv ∧ combine x.val = g.val := by
  obtain ⟨he,hs⟩ := (weight_condition d g.val).mp hg
  obtain ⟨he',hs'⟩ := (weight_condition d g.inv).mp ((blockLeviSubgroup A (weight d)).inv_mem hg)
  exact ⟨⟨extract g.val, extract g.inv,
    combine_injective (by rw [map_mul, he, he', g.val_inv, map_one]),
    combine_injective (by rw [map_mul, he', he, g.inv_val, map_one])⟩, hs, hs', he⟩

theorem diagonal_condition (x : Data J n A) :
    (∀ i j, regular J n i ≠ regular J n j → combine x i j = 0) ↔
      ∀ a i j, i ≠ j → x.1 a i j = 0 := by
  rw [regular, weight_combine]
  simp only [Supported, ne_eq, Fin.val_inj]

theorem triangular_condition (x : Data J n A) :
    (∀ i j, regular J n i < regular J n j → combine x i j = 0) ↔
      ∀ a i j, j < i → x.1 a i j = 0 := by
  constructor
  · intro h a i j hij
    rw [← combine_block]
    exact h _ _ ((regular_lt a i j).mpr hij)
  · rintro h (⟨i,a⟩ | a) (⟨j,b⟩ | b) hij
    · by_cases hab : a = b
      · subst b; rw [combine_block]; exact h _ _ _ ((regular_lt _ _ _).mp hij)
      · exact blockDiagonal_apply_ne _ _ _ hab
    · rfl
    · rfl
    · exact diagonal_apply_ne _ (fun h => hij.ne (congrArg _ (congrArg Sum.inr h)))

theorem unipotent_condition (x : Data J n A) :
    (∀ i j, regular J n i ≤ regular J n j → combine x i j = (1 : Matrix _ _ A) i j) ↔
      (∀ a i j, j < i → x.1 a i j = 0) ∧ x.2 = 1 ∧ ∀ a i, x.1 a i i = 1 := by
  rw [← triangular_condition]
  constructor
  · intro h
    refine ⟨fun i j hij => (h i j hij.le).trans (one_apply_ne (ne_of_apply_ne _ hij.ne)), ?_, ?_⟩
    · funext a
      simpa using h (.inr a) (.inr a) le_rfl
    · intro a i
      simpa using h (.inl (i,a)) (.inl (i,a)) le_rfl
  · rintro ⟨ht,hμ,hd⟩ i j hij
    rcases hij.eq_or_lt with he|hl
    · obtain rfl := regular_injective he
      rcases i with ⟨i,a⟩ | a <;> simp [hμ, hd]
    · exact (ht i j hl).trans (one_apply_ne (ne_of_apply_ne _ hl.ne)).symm

end Langlands.GroupScheme.BlockCoordinates
