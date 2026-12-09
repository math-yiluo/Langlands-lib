import Langlands.BaseChange.Unitary.KottwitzFixedPointStatement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-! The two commuting generating pairs in Kottwitz's cyclic extension. -/

namespace Langlands.BaseChange.Unitary

universe u

variable {A : Type u} [Group A]

namespace KottwitzCyclic

/-- The action of the infinite cyclic group with generator `σ`. -/
def cyclicAction (σ : MulAut A) : Multiplicative ℤ →* MulAut A where
  toFun n := σ ^ n.toAdd
  map_one' := zpow_zero σ
  map_mul' n m := zpow_add σ n.toAdd m.toAdd

/-- The semidirect product with the infinite cyclic group. -/
abbrev Extension (σ : MulAut A) := SemidirectProduct A (Multiplicative ℤ) (cyclicAction σ)

variable (σ : MulAut A)

/-- The inclusion of the ambient group in the cyclic extension. -/
abbrev base : A →* Extension σ := SemidirectProduct.inl

/-- The inclusion of the powers of the cyclic generator. -/
abbrev cycle (n : ℤ) : Extension σ := SemidirectProduct.inr (Multiplicative.ofAdd n)

/-- The word `x σ^n` in the cyclic extension. -/
def word (x : A) (n : ℤ) : Extension σ := ⟨x, Multiplicative.ofAdd n⟩

@[simp] theorem word_left (x : A) (n : ℤ) : (word σ x n).left = x := rfl

@[simp] theorem word_right (x : A) (n : ℤ) : (word σ x n).right = Multiplicative.ofAdd n := rfl

@[simp] theorem base_left (x : A) : (base σ x).left = x := rfl

@[simp] theorem cycle_left (n : ℤ) : (cycle σ n).left = 1 := rfl

@[simp] theorem cycle_right (n : ℤ) : (cycle σ n).right = Multiplicative.ofAdd n := rfl

@[simp] theorem cycle_zero : cycle σ 0 = 1 := map_one SemidirectProduct.inr

@[simp] theorem cycle_zpow (m n : ℤ) : cycle σ m ^ n = cycle σ (m * n) := by
  rw [← map_zpow, ← Int.ofAdd_mul]

@[simp] theorem base_mul_cycle (x : A) (n : ℤ) : base σ x * cycle σ n = word σ x n := by
  ext <;> simp

theorem word_mul (x y : A) (m n : ℤ) :
    word σ x m * word σ y n = word σ (x * (σ ^ m) y) (m + n) := rfl

@[simp] theorem word_mul_cycle_left (g : Extension σ) (n : ℤ) :
    (g * cycle σ n).left = g.left := by simp

@[simp] theorem word_conj (c x : A) (n : ℤ) :
    MulAut.conj (base σ c) (word σ x n) = word σ (c * x * (σ ^ n) c⁻¹) n := by
  rw [MulAut.conj_apply, ← map_inv]
  change word σ c 0 * word σ x n * word σ c⁻¹ 0 = _
  rw [word_mul, word_mul]
  simp

theorem commute_base_cycle_iff (x : A) (n : ℤ) :
    Commute (base σ x) (cycle σ n) ↔ (σ ^ n) x = x := by
  change word σ x 0 * word σ 1 n = word σ 1 n * word σ x 0 ↔ _
  simp only [word_mul, zpow_zero, MulAut.one_apply, mul_one, one_mul, zero_add, add_zero]
  constructor
  · intro h
    exact (congrArg SemidirectProduct.left h).symm
  · intro h
    rw [h]

theorem commute_word_cycle_iff (x : A) (j l : ℤ) :
    Commute (word σ x j) (cycle σ l) ↔ (σ ^ l) x = x := by
  change word σ x j * word σ 1 l = word σ 1 l * word σ x j ↔ _
  simp only [word_mul, map_one, mul_one, one_mul, add_comm l j]
  constructor
  · intro h
    exact (congrArg SemidirectProduct.left h).symm
  · intro h
    rw [h]

private theorem combine_exponents {x y : A} (h : Commute x y) (m n p q r s : ℤ) :
    (x ^ m * y ^ n) ^ r * (x ^ p * y ^ q) ^ s =
      x ^ (m * r + p * s) * y ^ (n * r + q * s) := by
  rw [(h.zpow_zpow m n).mul_zpow, (h.zpow_zpow p q).mul_zpow]
  simp only [← zpow_mul]
  rw [zpow_add, zpow_add]
  calc
    _ = x ^ (m * r) * (y ^ (n * r) * x ^ (p * s)) * y ^ (q * s) := by simp only [mul_assoc]
    _ = _ := by rw [← (h.zpow_zpow (p * s) (n * r)).eq]; simp only [mul_assoc]

theorem commute_exponent_words {x y : A} (h : Commute x y) (m n p q : ℤ) :
    Commute (x ^ m * y ^ n) (x ^ p * y ^ q) :=
  ((Commute.zpow_zpow_self x m p).mul_right (h.zpow_zpow m q)).mul_left
    ((h.symm.zpow_zpow n p).mul_right (Commute.zpow_zpow_self y n q))

variable {l : ℕ} (t : KottwitzTwist l)

/-- The first inverse change of generators recovers the element of cyclic coordinate zero. -/
theorem inv_basis_base {x y : A} (h : Commute x y) :
    (x ^ t.b * y ^ t.j) ^ (l : ℤ) * (x ^ t.a * y ^ (l : ℤ)) ^ (-t.j) = x := by
  rw [combine_exponents h]
  rw [show t.b * l + t.a * -t.j = 1 by linarith [t.bezout],
    show t.j * l + l * -t.j = 0 by ring]
  simp

/-- The second inverse change of generators recovers the generator of the cyclic group. -/
theorem inv_basis_cycle {x y : A} (h : Commute x y) :
    (x ^ t.b * y ^ t.j) ^ (-t.a) * (x ^ t.a * y ^ (l : ℤ)) ^ t.b = y := by
  rw [combine_exponents h]
  rw [show t.b * -t.a + t.a * t.b = 0 by ring,
    show t.j * -t.a + l * t.b = 1 by linarith [t.bezout]]
  simp

/-- Recover the first original generator from the inverse change of basis. -/
theorem basis_first {v u : A} (h : Commute v u) :
    (v ^ (l : ℤ) * u ^ (-t.j)) ^ t.a * (v ^ (-t.a) * u ^ t.b) ^ (l : ℤ) = u := by
  rw [combine_exponents h]
  rw [show (l : ℤ) * t.a + -t.a * l = 0 by ring,
    show -t.j * t.a + t.b * l = 1 by linarith [t.bezout]]
  simp

/-- Recover the second original generator from the inverse change of basis. -/
theorem basis_second {v u : A} (h : Commute v u) :
    (v ^ (l : ℤ) * u ^ (-t.j)) ^ t.b * (v ^ (-t.a) * u ^ t.b) ^ t.j = v := by
  rw [combine_exponents h]
  rw [show (l : ℤ) * t.b + -t.a * t.j = 1 by linarith [t.bezout],
    show -t.j * t.b + t.b * t.j = 0 by ring]
  simp

end KottwitzCyclic

namespace KottwitzLevel

open KottwitzCyclic

variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)

local notation "ι" => base D.σ
local notation "s" => cycle D.σ

/-- In the cyclic extension, the forward equations transport the two generators
with exponent columns `(a,l)` and `(b,j)`. -/
theorem correspondsThrough_iff_words (γ : D.G) (δ : D.GE) (c : A) :
    D.correspondsThrough t γ δ c ↔
      MulAut.conj (ι c) (word D.σ ((γ : A) ^ t.a) D.l) = s D.l ∧
      MulAut.conj (ι c) (word D.σ ((γ : A) ^ t.b) t.j) = word D.σ δ t.j := by
  have hw (x y : A) (n : ℤ) : word D.σ x n = word D.σ y n ↔ x = y :=
    ⟨congrArg SemidirectProduct.left, fun h => congrArg (fun z => word D.σ z n) h⟩
  change _ ↔ _ = word D.σ 1 _ ∧ _
  simp only [word_conj, hw, correspondsThrough, zpow_natCast]
  refine and_congr ?_ eq_comm
  constructor
  · intro ha
    rw [ha]
    simp [map_inv]
  · intro h
    have he := congrArg (fun x : A => c⁻¹ * x * (D.σ ^ D.l) c) h
    simp only [map_inv] at he
    calc
      (γ : A) ^ t.a = c⁻¹ * (c * (γ : A) ^ t.a * ((D.σ ^ D.l) c)⁻¹) * (D.σ ^ D.l) c := by group
      _ = c⁻¹ * (D.σ ^ D.l) c := by simpa using he

theorem commute_ordinary (γ : D.G) : Commute (ι (γ : A)) (s 1) :=
  (commute_base_cycle_iff D.σ _ _).mpr (by rw [zpow_one]; exact γ.property)

theorem commute_twisted (δ : D.GE) :
    Commute (word D.σ (δ : A) t.j) (s D.l) :=
  (commute_word_cycle_iff D.σ _ _ _).mpr (by rw [zpow_natCast]; exact δ.property)

/-- The word corresponding to `γ` after changing back to the original generators. -/
def normWord (δ : D.GE) : Extension D.σ :=
  word D.σ (δ : A) t.j ^ D.l * s (D.l : ℤ) ^ (-t.j)

/-- The word corresponding to `σ` after changing back to the original generators. -/
def langWord (δ : D.GE) : Extension D.σ :=
  word D.σ (δ : A) t.j ^ (-t.a) * s (D.l : ℤ) ^ t.b

/-- The inverse equations (C) and (D) for the two original generators. -/
theorem correspondsThrough_iff_inverseWords (γ : D.G) (δ : D.GE) (c : A) :
    D.correspondsThrough t γ δ c ↔
      MulAut.conj (ι c) (ι (γ : A)) = D.normWord t δ ∧
      MulAut.conj (ι c) (s 1) = D.langWord t δ := by
  let e := MulAut.conj (ι c)
  let x := ι (γ : A)
  let y := s 1
  let v := word D.σ (δ : A) t.j
  let u := s D.l
  have hx (n m : ℤ) : x ^ n * y ^ m = word D.σ ((γ : A) ^ n) m := by
    change (base D.σ (γ : A)) ^ n * cycle D.σ 1 ^ m = _
    rw [← (base D.σ).map_zpow, cycle_zpow, one_mul, base_mul_cycle]
  rw [correspondsThrough_iff_words, ← hx, ← hx]
  change (e (x ^ t.a * y ^ (D.l : ℤ)) = u ∧ e (x ^ t.b * y ^ t.j) = v) ↔
    (e x = v ^ D.l * u ^ (-t.j) ∧ e y = v ^ (-t.a) * u ^ t.b)
  constructor
  · rintro ⟨h₁, h₂⟩
    have h : Commute x y := D.commute_ordinary γ
    constructor
    · have he := congrArg e (inv_basis_base t h)
      rw [map_mul e, map_zpow e, map_zpow e, h₁, h₂, zpow_natCast] at he
      exact he.symm
    · have he := congrArg e (inv_basis_cycle t h)
      rw [map_mul e, map_zpow e, map_zpow e, h₁, h₂] at he
      exact he.symm
  · rintro ⟨hx', hy'⟩
    simp only [map_mul, map_zpow, hx', hy']
    have hv : Commute v u := D.commute_twisted t δ
    exact ⟨by simpa only [zpow_natCast] using basis_first t hv,
      by simpa only [zpow_natCast] using basis_second t hv⟩

/-- The basis change can be applied inside any subgroup of the cyclic extension. -/
theorem conjugatedPair_mem_iff {γ : D.G} {δ : D.GE} {c : A}
    (hc : D.correspondsThrough t γ δ c) (J : Subgroup (Extension D.σ)) :
    (MulAut.conj (ι c) (ι (γ : A)) ∈ J ∧ MulAut.conj (ι c) (s 1) ∈ J) ↔
      (s D.l ∈ J ∧ word D.σ (δ : A) t.j ∈ J) := by
  obtain ⟨hA, hB⟩ := (D.correspondsThrough_iff_words t γ δ c).mp hc
  obtain ⟨hC, hD⟩ := (D.correspondsThrough_iff_inverseWords t γ δ c).mp hc
  constructor
  · rintro ⟨hγ, hσ⟩
    have he (n m : ℤ) : MulAut.conj (ι c) (word D.σ ((γ : A) ^ n) m) ∈ J := by
      rw [← base_mul_cycle, (base D.σ).map_zpow, show s m = s 1 ^ m by simp,
        map_mul, map_zpow, map_zpow]
      exact J.mul_mem (J.zpow_mem hγ _) (J.zpow_mem hσ _)
    exact ⟨hA ▸ he t.a D.l, hB ▸ he t.b t.j⟩
  · rintro ⟨hσ, hδ⟩
    rw [hC, hD]
    exact ⟨J.mul_mem (J.pow_mem hδ _) (J.zpow_mem hσ _),
      J.mul_mem (J.zpow_mem hδ _) (J.zpow_mem hσ _)⟩

theorem normWord_right (δ : D.GE) : (D.normWord t δ).right = 1 := by
  change (SemidirectProduct.rightHom (D.normWord t δ)).toAdd = (1 : Multiplicative ℤ).toAdd
  rw [normWord, map_mul, map_pow, map_zpow]
  simp only [SemidirectProduct.rightHom_eq_right, toAdd_mul,
    Int.toAdd_pow, Int.toAdd_zpow, word_right, cycle_right, toAdd_ofAdd,
    toAdd_one]
  ring

theorem langWord_right (δ : D.GE) : (D.langWord t δ).right = Multiplicative.ofAdd 1 := by
  change (SemidirectProduct.rightHom (D.langWord t δ)).toAdd = (Multiplicative.ofAdd 1).toAdd
  rw [langWord, map_mul, map_zpow, map_zpow]
  simp only [SemidirectProduct.rightHom_eq_right, toAdd_mul,
    Int.toAdd_zpow, word_right, cycle_right, toAdd_ofAdd]
  linarith [t.bezout]

private theorem theta_pow_coe (x : D.GE) (n : ℕ) :
    ((D.theta t ^ n) x : A) = (D.σ ^ (t.j * n)) x := by
  rw [zpow_mul, zpow_natCast]
  induction n generalizing x with
  | zero => simp
  | succ n ih => simp only [pow_succ, MulAut.mul_apply, ih, theta_apply]

/-- The base coordinate of the norm word is the ordered norm on `G_E`. -/
theorem normWord_left (δ : D.GE) : (D.normWord t δ).left = (D.norm t δ : A) := by
  rw [normWord, cycle_zpow, word_mul_cycle_left]
  change _ = (D.GE.subtype (D.norm t δ))
  rw [norm, map_list_prod, List.map_map]
  have aux (n : ℕ) : (word D.σ (δ : A) t.j ^ n).left =
      ((List.range n).map fun i => ((D.theta t ^ i) δ : A)).prod := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, SemidirectProduct.mul_left, ih, List.range_succ, List.map_append,
        List.prod_append, List.map_singleton, List.prod_singleton]
      congr 1
      have hr : ((word D.σ (δ : A) t.j ^ n).right).toAdd = t.j * n := by
        change (SemidirectProduct.rightHom (word D.σ (δ : A) t.j ^ n)).toAdd = _
        rw [map_pow, Int.toAdd_pow]
        rfl
      change (D.σ ^ ((word D.σ (δ : A) t.j ^ n).right).toAdd) δ = ((D.theta t ^ n) δ : A)
      rw [hr, theta_pow_coe]
  exact aux D.l

/-- The norm formula is the base coordinate of the first inverse equation. -/
theorem norm_eq_conj {γ : D.G} {δ : D.GE} {c : A} (hc : D.correspondsThrough t γ δ c) :
    (D.norm t δ : A) = c * (γ : A) * c⁻¹ := by
  have h := congrArg SemidirectProduct.left ((D.correspondsThrough_iff_inverseWords t γ δ c).mp hc).1
  change (MulAut.conj (ι c) (word D.σ (γ : A) 0)).left = _ at h
  simpa only [word_conj, zpow_zero, MulAut.one_apply, word_left, D.normWord_left] using h.symm

/-- Solving (A′) gives the element in `G_E` via (B′). -/
theorem exists_twisted_of_lang {γ : D.G} {c : A}
    (hc : (γ : A) ^ t.a = c⁻¹ * (D.σ ^ D.l) c) : ∃ δ, D.correspondsThrough t γ δ c := by
  let d := c * (γ : A) ^ t.b * (D.σ ^ t.j) c⁻¹
  have A' : MulAut.conj (ι c) (word D.σ ((γ : A) ^ t.a) D.l) = s D.l := by
    change _ = word D.σ 1 _
    rw [word_conj, zpow_natCast, hc, map_inv]
    congr 1
    group
  have B' : MulAut.conj (ι c) (word D.σ ((γ : A) ^ t.b) t.j) = word D.σ d t.j :=
    word_conj _ _ _ _
  have he (n m : ℤ) : word D.σ ((γ : A) ^ n) m = (ι (γ : A)) ^ n * s 1 ^ m := by
    rw [cycle_zpow, one_mul, ← (base D.σ).map_zpow, base_mul_cycle]
  have hcomm : Commute (word D.σ d t.j) (s D.l) := by
    rw [← B', ← A', he, he]
    exact (commute_exponent_words (D.commute_ordinary γ) _ _ _ _).map
      (MulAut.conj (ι c)).toMonoidHom
  have hδ : d ∈ D.GE := by
    simpa only [mem_fixedSubgroup, zpow_natCast] using (commute_word_cycle_iff D.σ _ _ _).mp hcomm
  exact ⟨⟨d, hδ⟩, hc, rfl⟩

/-- Equation (D) gives a preimage in `G` via equation (C). -/
theorem exists_ordinary_of_lang {δ : D.GE} {c : A}
    (hc : MulAut.conj (ι c) (s 1) = D.langWord t δ) : ∃ γ, D.correspondsThrough t γ δ c := by
  let e := MulAut.conj (ι c)
  let x := e.symm (D.normWord t δ)
  have hright : x.right = 1 := by
    change ((MulAut.conj (ι c)).symm (D.normWord t δ)).right = _
    simp [MulAut.conj_symm_apply, D.normWord_right]
  have hx : ι x.left = x := SemidirectProduct.ext rfl hright.symm
  have he : e (ι x.left) = D.normWord t δ := by rw [hx, e.apply_symm_apply]
  have hcomm : Commute (D.normWord t δ) (D.langWord t δ) := by
    simp only [normWord, langWord, ← zpow_natCast (word D.σ (δ : A) t.j) D.l]
    exact commute_exponent_words (D.commute_twisted t δ) _ _ _ _
  have hγ : x.left ∈ D.G := by
    have hc' : e (s 1) = D.langWord t δ := hc
    have h' := hcomm.map e.symm.toMonoidHom
    have h'' : Commute (ι x.left) (s 1) := by
      simpa only [← he, ← hc', MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using h'
    have hfixed := (commute_base_cycle_iff D.σ _ _).mp h''
    rw [zpow_one] at hfixed
    exact hfixed
  refine ⟨⟨x.left, hγ⟩, (D.correspondsThrough_iff_inverseWords t _ _ _).mpr ⟨he, hc⟩⟩

end KottwitzLevel

end Langlands.BaseChange.Unitary
