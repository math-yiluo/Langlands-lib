import Langlands.Covering.KazhdanPatterson.TypeASteinberg
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Consequences of the type A Steinberg relations for a family in any group

Let `y` be a family of elements `y_α(t)` of a group `G`, indexed by the roots `α` of
`typeASteinbergData r` with `r ≠ 1` and by `t ∈ F`, satisfying root additivity (A) and the
commutator relations (B) (`SatisfiesSteinbergRelations`). This file derives the usual
consequences: conjugation of a root element by another one, by a Weyl element
`w_{ij}(a) = x_{ij}(a) x_{ji}(-a⁻¹) x_{ij}(a)` and by a torus element
`h_{ij}(a) = w_{ij}(a) w_{ij}(-1)`, and the rank-one relation (B′). These are the type A cases
of Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Lemma 37, and of Milnor,
*Introduction to Algebraic K-Theory*, Lemma 9.2. The results apply both to the Steinberg group
and to every group receiving a homomorphism from it.
-/

namespace Langlands.KazhdanPatterson.TypeAFamily

open Covering.BrylinskiDeligne
open scoped commutatorElement

section GroupLemmas

variable {G : Type*} [Group G]

theorem commutator_mul_right_of_mem_center {g x y : G} (h : ⁅g, y⁆ ∈ Subgroup.center G) :
    ⁅g, x * y⁆ = ⁅g, x⁆ * ⁅g, y⁆ := by
  have hc := Subgroup.mem_center_iff.mp h x⁻¹
  calc ⁅g, x * y⁆ = g * x * g⁻¹ * (⁅g, y⁆ * x⁻¹) := by
        simp only [commutatorElement_def]; group
    _ = ⁅g, x⁆ * ⁅g, y⁆ := by
        rw [← hc]; simp only [commutatorElement_def]; group

theorem commutator_mul_left_of_mem_center {g x y : G} (h : ⁅y, g⁆ ∈ Subgroup.center G) :
    ⁅x * y, g⁆ = ⁅y, g⁆ * ⁅x, g⁆ := by
  have hc := Subgroup.mem_center_iff.mp h x
  calc ⁅x * y, g⁆ = x * ⁅y, g⁆ * g * x⁻¹ * g⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = ⁅y, g⁆ * ⁅x, g⁆ := by
        rw [hc]; simp only [commutatorElement_def]; group

theorem commutator_mem_center_mul_right {g z x : G} (hz : z ∈ Subgroup.center G) :
    ⁅g, z * x⁆ = ⁅g, x⁆ := by
  have h₁ := Subgroup.mem_center_iff.mp hz g
  have h₂ := Subgroup.mem_center_iff.mp hz (g * x * g⁻¹ * x⁻¹)
  calc ⁅g, z * x⁆ = g * z * x * g⁻¹ * x⁻¹ * z⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = ⁅g, x⁆ := by
        rw [h₁]
        calc z * g * x * g⁻¹ * x⁻¹ * z⁻¹ = z * (g * x * g⁻¹ * x⁻¹) * z⁻¹ := by group
          _ = ⁅g, x⁆ := by rw [← h₂, commutatorElement_def]; group

theorem commutator_mem_center_mul_left {g z x : G} (hz : z ∈ Subgroup.center G) :
    ⁅z * x, g⁆ = ⁅x, g⁆ := by
  rw [← inv_inj, commutatorElement_inv, commutatorElement_inv,
    commutator_mem_center_mul_right hz]

theorem conj_eq_of_mem_center {z : G} (hz : z ∈ Subgroup.center G) (g : G) :
    MulAut.conj g z = z := by
  rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]

end GroupLemmas

variable {F : Type*} [Field F] {G : Type*} [Group G] {r : ℕ}
variable (y : TypeARoot (r + 1) → F → G)

/-- The element of the family at an ordered pair of positions, with value `1` when the
positions agree. -/
def x (i j : Fin (r + 1)) (t : F) : G :=
  if h : i ≠ j then y ⟨(i, j), h⟩ t else 1

/-- The Weyl element `x_{ij}(a) x_{ji}(-a⁻¹) x_{ij}(a)`. -/
def weyl (i j : Fin (r + 1)) (a : Fˣ) : G :=
  x y i j (a : F) * x y j i (-(a : F)⁻¹) * x y i j (a : F)

/-- The torus element `w_{ij}(a) w_{ij}(-1)`. -/
def tor (i j : Fin (r + 1)) (a : Fˣ) : G :=
  weyl y i j a * weyl y i j (-1)

/-- The torus defect `h_{ij}(a) h_{ij}(b) h_{ij}(ab)⁻¹`. -/
def defect (i j : Fin (r + 1)) (a b : Fˣ) : G :=
  tor y i j a * tor y i j b * (tor y i j (a * b))⁻¹

variable {y}

omit [Field F] in
theorem x_of_ne {i j : Fin (r + 1)} (h : i ≠ j) (t : F) : x y i j t = y ⟨(i, j), h⟩ t :=
  dite_eq_left h

omit [Field F] in
theorem x_self (i : Fin (r + 1)) (t : F) : x y i i t = 1 :=
  dite_eq_right (not_not.mpr rfl)

theorem weyl_of_ne {i j : Fin (r + 1)} (h : i ≠ j) (a : Fˣ) :
    weyl y i j a = (typeASteinbergData r).weylWord y ⟨(i, j), h⟩ a := by
  rw [weyl, x_of_ne h, x_of_ne h.symm]
  rfl

theorem tor_of_ne {i j : Fin (r + 1)} (h : i ≠ j) (a : Fˣ) :
    tor y i j a = (typeASteinbergData r).torusWord y ⟨(i, j), h⟩ a := by
  rw [tor, weyl_of_ne h, weyl_of_ne h]
  rfl

theorem defect_of_ne {i j : Fin (r + 1)} (h : i ≠ j) (a b : Fˣ) :
    defect y i j a b = (typeASteinbergData r).torusDefectWord y ⟨(i, j), h⟩ a b := by
  rw [defect, tor_of_ne h, tor_of_ne h, tor_of_ne h]
  rfl

omit [Field F] in
theorem map_x {H : Type*} [Group H] (f : G →* H) (i j : Fin (r + 1)) (t : F) :
    f (x y i j t) = x (fun α s => f (y α s)) i j t := by
  by_cases h : i = j
  · subst h; rw [x_self, x_self, map_one]
  · rw [x_of_ne h, x_of_ne h]

theorem map_weyl {H : Type*} [Group H] (f : G →* H) (i j : Fin (r + 1)) (a : Fˣ) :
    f (weyl y i j a) = weyl (fun α s => f (y α s)) i j a := by
  simp only [weyl, map_mul, map_x]

theorem map_tor {H : Type*} [Group H] (f : G →* H) (i j : Fin (r + 1)) (a : Fˣ) :
    f (tor y i j a) = tor (fun α s => f (y α s)) i j a := by
  simp only [tor, map_mul, map_weyl]

theorem map_defect {H : Type*} [Group H] (f : G →* H) (i j : Fin (r + 1)) (a b : Fˣ) :
    f (defect y i j a b) = defect (fun α s => f (y α s)) i j a b := by
  simp only [defect, map_mul, map_inv, map_tor]

/-- The exponent by which conjugation with `h_{ij}(a)` scales the parameter of `x_{kl}`: the
pairing of the coroot of `(i, j)` with the root `(k, l)`. -/
def pairing (i j k l : Fin (r + 1)) : ℤ :=
  (if k = i then 1 else 0) - (if k = j then 1 else 0) - (if l = i then 1 else 0) +
    (if l = j then 1 else 0)

/-- An automorphism carrying the elements at `(a, b)` and `(b, a)` to those at `(c, d)` and
`(d, c)` carries the Weyl elements accordingly. -/
theorem conj_weyl_of {g : G} {a b c d : Fin (r + 1)}
    (h₁ : ∀ t, MulAut.conj g (x y a b t) = x y c d t)
    (h₂ : ∀ t, MulAut.conj g (x y b a t) = x y d c t) (u : Fˣ) :
    MulAut.conj g (weyl y a b u) = weyl y c d u := by
  simp only [weyl, map_mul, h₁, h₂]

theorem conj_tor_of {g : G} {a b c d : Fin (r + 1)}
    (h₁ : ∀ t, MulAut.conj g (x y a b t) = x y c d t)
    (h₂ : ∀ t, MulAut.conj g (x y b a t) = x y d c t) (u : Fˣ) :
    MulAut.conj g (tor y a b u) = tor y c d u := by
  simp only [tor, map_mul, conj_weyl_of h₁ h₂]

theorem conj_defect_of {g : G} {a b c d : Fin (r + 1)}
    (h₁ : ∀ t, MulAut.conj g (x y a b t) = x y c d t)
    (h₂ : ∀ t, MulAut.conj g (x y b a t) = x y d c t) (u v : Fˣ) :
    MulAut.conj g (defect y a b u v) = defect y c d u v := by
  simp only [defect, map_mul, map_inv, conj_tor_of h₁ h₂]

section Relations

variable (hy : (typeASteinbergData r).SatisfiesSteinbergRelations y)
include hy

theorem x_add (i j : Fin (r + 1)) (s t : F) : x y i j s * x y i j t = x y i j (s + t) := by
  by_cases h : i = j
  · subst h; simp [x_self]
  · simp only [x_of_ne h]
    exact hy.1 _ s t

theorem x_zero (i j : Fin (r + 1)) : x y i j (0 : F) = 1 := by
  apply mul_left_cancel (a := x y i j 0)
  rw [x_add hy, add_zero, mul_one]

theorem x_neg (i j : Fin (r + 1)) (t : F) : x y i j (-t) = (x y i j t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [x_add hy, neg_add_cancel, x_zero hy]

theorem weyl_neg (i j : Fin (r + 1)) (a : Fˣ) : weyl y i j (-a) = (weyl y i j a)⁻¹ := by
  simp [weyl, x_neg hy, mul_inv_rev, mul_assoc]

theorem tor_one (i j : Fin (r + 1)) : tor y i j 1 = 1 := by
  rw [tor, weyl_neg hy, mul_inv_cancel]

theorem weyl_eq_tor_mul (i j : Fin (r + 1)) (a : Fˣ) :
    weyl y i j a = tor y i j a * weyl y i j 1 := by
  rw [tor, weyl_neg hy, inv_mul_cancel_right]

theorem conj_weyl_of_neg {i j : Fin (r + 1)} {a : Fˣ} {g k : G}
    (h : MulAut.conj (weyl y i j (-a)) g = k) : MulAut.conj (weyl y i j a) k = g := by
  rw [← h, ← MulAut.mul_apply, ← map_mul, weyl_neg hy, mul_inv_cancel, map_one,
    MulAut.one_apply]

omit hy in
theorem conj_tor (i j : Fin (r + 1)) (a : Fˣ) (g : G) :
    MulAut.conj (tor y i j a) g =
      MulAut.conj (weyl y i j a) (MulAut.conj (weyl y i j (-1)) g) := by
  rw [tor, map_mul, MulAut.mul_apply]

variable (hr : r ≠ 1)
include hr

/-- The commutator relation (B) of the data, available since `r ≠ 1`. -/
theorem commutator (α β : TypeARoot (r + 1)) (h : β ≠ (typeASteinbergData r).opposite α)
    (t u : F) : ⁅y α t, y β u⁆ = (typeASteinbergData r).commutatorProduct y α β h t u := by
  have H := hy.2
  have hrank : (typeASteinbergData r).rank = .atLeastTwo := ite_eq_right hr
  rw [hrank] at H
  exact H α β h t u

/-- The commutator of consecutive elements. -/
theorem x_commutator {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (t u : F) : ⁅x y i j t, x y j k u⁆ = x y i k (t * u) := by
  have hne : (⟨(j, k), hjk⟩ : TypeARoot (r + 1)) ≠
      (typeASteinbergData r).opposite ⟨(i, j), hij⟩ := by
    intro he
    apply hik
    have := congrArg (fun γ : TypeARoot (r + 1) => γ.val.2) he
    exact this.symm
  rw [x_of_ne hij, x_of_ne hjk, x_of_ne hik, commutator hy hr _ _ hne]
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_left rfl]
  simp [SteinbergCommTerm.parameter]

/-- Elements whose pairs do not concatenate commute. -/
theorem x_commute {i j k l : Fin (r + 1)} (hjk : j ≠ k) (hli : l ≠ i) (t u : F) :
    Commute (x y i j t) (x y k l u) := by
  by_cases hij : i = j
  · subst hij; rw [x_self]; exact Commute.one_left _
  by_cases hkl : k = l
  · subst hkl; rw [x_self]; exact Commute.one_right _
  have hne : (⟨(k, l), hkl⟩ : TypeARoot (r + 1)) ≠
      (typeASteinbergData r).opposite ⟨(i, j), hij⟩ := by
    intro he
    apply hjk
    have := congrArg (fun γ : TypeARoot (r + 1) => γ.val.1) he
    exact this.symm
  show x y i j t * x y k l u = x y k l u * x y i j t
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [x_of_ne hij, x_of_ne hkl, commutator hy hr _ _ hne]
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_right hjk, dite_eq_right hli]
  simp

theorem conj_x_of_commute {i j k l : Fin (r + 1)} (hjk : j ≠ k) (hli : l ≠ i) (t u : F) :
    MulAut.conj (x y i j t) (x y k l u) = x y k l u := by
  rw [MulAut.conj_apply, (x_commute hy hr hjk hli t u).eq, mul_inv_cancel_right]

theorem conj_x_consec {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (t u : F) : MulAut.conj (x y i j t) (x y j k u) = x y i k (t * u) * x y j k u := by
  rw [MulAut.conj_apply, ← x_commutator hy hr hij hjk hik t u, commutatorElement_def]
  group

theorem conj_x_consec' {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (t u : F) : MulAut.conj (x y j k u) (x y i j t) = x y i k (-(t * u)) * x y i j t := by
  rw [MulAut.conj_apply, x_neg hy, ← x_commutator hy hr hij hjk hik t u, commutatorElement_def]
  group

omit hy in
/-- Three distinct positions exist when `r ≠ 1` and two distinct positions exist. -/
theorem exists_third {i j : Fin (r + 1)} (hij : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.univ : Finset (Fin (r + 1))) ⊆ {i, j} := by
    intro k _
    by_cases hk : k = i
    · simp [hk]
    · simp [hcon k hk]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have h2 : ({i, j} : Finset (Fin (r + 1))).card ≤ 2 := Finset.card_le_two
  have hr0 : r = 0 := by omega
  subst hr0
  apply hij
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  omega

section Conjugation

variable {i j k : Fin (r + 1)} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
include hij hki hkj

/-- Conjugation by `w_{ij}(a)` sends `x_{ik}(u)` to `x_{jk}(-a⁻¹ u)`. -/
theorem conj_weyl_left (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y i k u) = x y j k (-(a : F)⁻¹ * u) := by
  have hs : (a : F) * (-(a : F)⁻¹ * u) + u = 0 := by
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ a.ne_zero]; ring
  simp only [weyl, map_mul, MulAut.mul_apply]
  rw [conj_x_of_commute hy hr hij.symm hki, conj_x_consec hy hr hij.symm hki.symm hkj.symm,
    map_mul, conj_x_consec hy hr hij hkj.symm hki.symm, conj_x_of_commute hy hr hij.symm hki,
    mul_assoc, (x_commute hy hr hki hkj _ _).eq, ← mul_assoc, x_add hy, hs, x_zero hy, one_mul]

/-- Conjugation by `w_{ij}(a)` sends `x_{kj}(u)` to `x_{ki}(a⁻¹ u)`. -/
theorem conj_weyl_right' (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y k j u) = x y k i ((a : F)⁻¹ * u) := by
  have hs : -(u * -(a : F)⁻¹) = (a : F)⁻¹ * u := by ring
  have ht : -((a : F)⁻¹ * u * (a : F)) + u = 0 := by
    rw [mul_comm ((a : F)⁻¹) u, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one, neg_add_cancel]
  simp only [weyl, map_mul, MulAut.mul_apply]
  rw [conj_x_of_commute hy hr hkj.symm hij.symm, conj_x_consec' hy hr hkj hij.symm hki, map_mul,
    hs, conj_x_consec' hy hr hki hij hkj, conj_x_of_commute hy hr hkj.symm hij.symm, mul_assoc,
    (x_commute hy hr hki.symm hkj.symm _ _).eq, ← mul_assoc, x_add hy, ht, x_zero hy, one_mul]

/-- Conjugation by `w_{ij}(a)` sends `x_{jk}(u)` to `x_{ik}(a u)`. -/
theorem conj_weyl_right (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y j k u) = x y i k ((a : F) * u) := by
  apply conj_weyl_of_neg hy
  rw [conj_weyl_left hy hr hij hki hkj]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg]
  field_simp

/-- Conjugation by `w_{ij}(a)` sends `x_{ki}(u)` to `x_{kj}(-a u)`. -/
theorem conj_weyl_left' (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y k i u) = x y k j (-((a : F) * u)) := by
  apply conj_weyl_of_neg hy
  rw [conj_weyl_right' hy hr hij hki hkj]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg]
  field_simp

theorem conj_tor_left (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y i k u) = x y i k ((a : F) * u) := by
  rw [conj_tor, conj_weyl_left hy hr hij hki hkj, conj_weyl_right hy hr hij hki hkj]
  congr 1
  simp

theorem conj_tor_right (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y j k u) = x y j k ((a : F)⁻¹ * u) := by
  rw [conj_tor, conj_weyl_right hy hr hij hki hkj, conj_weyl_left hy hr hij hki hkj]
  congr 1
  simp

theorem conj_tor_left' (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y k i u) = x y k i ((a : F)⁻¹ * u) := by
  rw [conj_tor, conj_weyl_left' hy hr hij hki hkj, conj_weyl_right' hy hr hij hki hkj]
  congr 1
  simp

theorem conj_tor_right' (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y k j u) = x y k j ((a : F) * u) := by
  rw [conj_tor, conj_weyl_right' hy hr hij hki hkj, conj_weyl_left' hy hr hij hki hkj]
  congr 1
  simp

end Conjugation

/-- Conjugation by a Weyl element fixes elements at disjoint positions. -/
theorem conj_weyl_disjoint {i j k l : Fin (r + 1)} (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y k l u) = x y k l u := by
  simp only [weyl, map_mul, MulAut.mul_apply]
  rw [conj_x_of_commute hy hr hkj.symm hli, conj_x_of_commute hy hr hki.symm hlj,
    conj_x_of_commute hy hr hkj.symm hli]

theorem conj_tor_disjoint {i j k l : Fin (r + 1)} (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y k l u) = x y k l u := by
  rw [conj_tor, conj_weyl_disjoint hy hr hki hkj hli hlj,
    conj_weyl_disjoint hy hr hki hkj hli hlj]

/-- Conjugation of an element by its own Weyl element, from the commutator relations. -/
theorem conj_weyl_self {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y i j u) = x y j i (-((a : F)⁻¹ * u * (a : F)⁻¹)) := by
  obtain ⟨k, hki, hkj⟩ := exists_third hr hij
  have hc := x_commutator (y := y) hy hr hki.symm hkj hij u 1
  rw [mul_one] at hc
  rw [← hc, map_commutatorElement, conj_weyl_left hy hr hij hki hkj,
    conj_weyl_right' hy hr hij hki hkj, x_commutator hy hr hkj.symm hki hij.symm]
  congr 1
  ring

theorem conj_weyl_self' {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (weyl y i j a) (x y j i u) = x y i j (-((a : F) * u * (a : F))) := by
  apply conj_weyl_of_neg hy
  rw [conj_weyl_self hy hr hij]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg]
  field_simp

theorem conj_tor_self {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y i j u) = x y i j ((a : F) ^ 2 * u) := by
  rw [conj_tor, conj_weyl_self hy hr hij, conj_weyl_self' hy hr hij]
  congr 1
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one]
  ring

theorem conj_tor_self' {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (tor y i j a) (x y j i u) = x y j i (((a : F) ^ 2)⁻¹ * u) := by
  rw [conj_tor, conj_weyl_self' hy hr hij, conj_weyl_self hy hr hij]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg, Units.val_one]
  field_simp

/-- The rank-one relation (B′) for every pair of positions, derived from (A) and (B). -/
theorem weyl_rankOne {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    weyl y i j a * x y i j u * weyl y i j (-a) = x y j i (-((a : F) ^ (-2 : ℤ)) * u) := by
  rw [weyl_neg hy, ← MulAut.conj_apply, conj_weyl_self hy hr hij]
  congr 1
  rw [zpow_neg, zpow_two, mul_inv]
  ring

section Torus

/-- Conjugation by `h_{ij}(a)` multiplies the parameter of `x_{kl}` by `a` to the power
`pairing i j k l`. -/
theorem conj_tor_x {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (k l : Fin (r + 1)) (u : F) :
    MulAut.conj (tor y i j a) (x y k l u) = x y k l ((a : F) ^ pairing i j k l * u) := by
  by_cases hkl : k = l
  · rw [hkl, x_self, x_self, map_one]
  by_cases hki : k = i
  · rw [hki] at hkl ⊢
    by_cases hlj : l = j
    · rw [hlj]
      have hp : pairing i j i j = 2 := by simp [pairing, hij, hij.symm]
      rw [conj_tor_self hy hr hij, hp, zpow_two, sq]
    · have hli : l ≠ i := Ne.symm hkl
      have hp : pairing i j i l = 1 := by simp [pairing, hij, hli, hlj]
      rw [conj_tor_left hy hr hij hli hlj, hp, zpow_one]
  by_cases hkj : k = j
  · rw [hkj] at hkl ⊢
    by_cases hli : l = i
    · rw [hli]
      have hp : pairing i j j i = -2 := by simp [pairing, hij, hij.symm]
      rw [conj_tor_self' hy hr hij, hp, zpow_neg, zpow_two, sq]
    · have hlj : l ≠ j := Ne.symm hkl
      have hp : pairing i j j l = -1 := by simp [pairing, hij.symm, hli, hlj]
      rw [conj_tor_right hy hr hij hli hlj, hp, zpow_neg_one]
  by_cases hli : l = i
  · rw [hli]
    have hp : pairing i j k i = -1 := by simp [pairing, hki, hkj, hij]
    rw [conj_tor_left' hy hr hij hki hkj, hp, zpow_neg_one]
  by_cases hlj : l = j
  · rw [hlj]
    have hp : pairing i j k j = 1 := by simp [pairing, hki, hkj, hij.symm]
    rw [conj_tor_right' hy hr hij hki hkj, hp, zpow_one]
  have hp : pairing i j k l = 0 := by simp [pairing, hki, hkj, hli, hlj]
  rw [conj_tor_disjoint hy hr hki hkj hli hlj, hp, zpow_zero, one_mul]

theorem conj_tor_inv_x {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (k l : Fin (r + 1)) (u : F) :
    MulAut.conj (tor y i j a)⁻¹ (x y k l u) = x y k l ((a : F) ^ (-pairing i j k l) * u) := by
  have h := conj_tor_x hy hr hij a k l ((a : F) ^ (-pairing i j k l) * u)
  rw [← mul_assoc, ← zpow_add₀ (Units.ne_zero a), add_neg_cancel, zpow_zero, one_mul] at h
  rw [← h, map_inv, ← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]

/-- Conjugation by a torus defect fixes every element of the family. -/
theorem conj_defect_x {i j : Fin (r + 1)} (hij : i ≠ j) (a b : Fˣ) (k l : Fin (r + 1)) (u : F) :
    MulAut.conj (defect y i j a b) (x y k l u) = x y k l u := by
  simp only [defect, map_mul, MulAut.mul_apply]
  rw [conj_tor_inv_x hy hr hij, conj_tor_x hy hr hij, conj_tor_x hy hr hij]
  congr 1
  have ha := zpow_ne_zero (pairing i j k l) a.ne_zero
  have hb := zpow_ne_zero (pairing i j k l) b.ne_zero
  rw [Units.val_mul, zpow_neg, mul_zpow, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero ha hb),
    one_mul]

/-- Conjugation by `h_{ij}(u)` carries `w_{ik}(v)` to `w_{ik}(uv)` when `j ∉ {i, k}`. -/
theorem conj_tor_weyl {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u v : Fˣ) : MulAut.conj (tor y i j u) (weyl y i k v) = weyl y i k (u * v) := by
  have h₁ : pairing i j i k = 1 := by simp [pairing, hij, hik.symm, hjk.symm]
  have h₂ : pairing i j k i = -1 := by simp [pairing, hij, hik.symm, hjk.symm]
  simp only [weyl, map_mul]
  rw [conj_tor_x hy hr hij, conj_tor_x hy hr hij, h₁, h₂, zpow_one, zpow_neg_one, Units.val_mul,
    mul_inv, mul_neg, mul_comm ((u : F)⁻¹)]

/-- Conjugation by `h_{ij}(u)` carries `h_{ik}(v)` to `h_{ik}(uv) h_{ik}(u)⁻¹` when
`j ∉ {i, k}`. -/
theorem conj_tor_tor {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u v : Fˣ) :
    MulAut.conj (tor y i j u) (tor y i k v) = tor y i k (u * v) * (tor y i k u)⁻¹ := by
  show MulAut.conj (tor y i j u) (weyl y i k v * weyl y i k (-1)) = _
  rw [map_mul, conj_tor_weyl hy hr hij hjk hik, conj_tor_weyl hy hr hij hjk hik, tor, tor,
    mul_neg_one, weyl_neg hy i k u]
  group

/-- Milnor's commutator formula: `[h_{ij}(u), h_{ik}(v)]` is the inverse of the torus defect
`h_{ik}(v) h_{ik}(u) h_{ik}(vu)⁻¹` when `j ∉ {i, k}`. -/
theorem commutator_tor_tor {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (u v : Fˣ) : ⁅tor y i j u, tor y i k v⁆ = (defect y i k v u)⁻¹ := by
  have h := conj_tor_tor hy hr hij hjk hik u v
  rw [MulAut.conj_apply] at h
  rw [commutatorElement_def, h, defect, mul_comm v u]
  group

end Torus

end Relations

end Langlands.KazhdanPatterson.TypeAFamily
