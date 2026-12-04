import Langlands.Covering.KazhdanPatterson.TypeASteinberg
import Mathlib.Tactic.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Consequences of the type A Steinberg relations in rank at least two

In the torus-defect quotient `TorusDefectQuotient F (typeASteinbergData r)` with `r ≥ 2`, the
root generators `x_{ij}(t)` satisfy the commutator relations (B) of the data. This file derives
the usual consequences: the conjugation of a root generator by another one, by a Weyl word
`w_{ij}(a) = x_{ij}(a) x_{ji}(-a⁻¹) x_{ij}(a)` and by a torus word `h_{ij}(a) = w_{ij}(a) w_{ij}(-1)`,
the rank-one relation (B′) `w_{ij}(a) x_{ij}(u) w_{ij}(-a) = x_{ji}(-a⁻² u)`, and the
homomorphism between torus-defect quotients induced by an injective map of positions.
These are the type A cases of Steinberg, *Lectures on Chevalley Groups*, Chapter 6, Lemma 37.
-/

namespace Langlands.Covering.BrylinskiDeligne.TypeAHigherRank

open Langlands.KazhdanPatterson
open scoped commutatorElement

variable {F : Type*} [Field F] {r : ℕ}

/-- The root generator at an ordered pair of positions, with value `1` when the positions
agree. -/
noncomputable def x (r : ℕ) (F : Type*) [Field F] (i j : Fin (r + 1)) (t : F) :
    TorusDefectQuotient F (typeASteinbergData r) :=
  if h : i ≠ j then TorusDefectQuotient.rootGenerator _ ⟨(i, j), h⟩ t else 1

theorem x_of_ne {i j : Fin (r + 1)} (h : i ≠ j) (t : F) :
    x r F i j t = TorusDefectQuotient.rootGenerator _ ⟨(i, j), h⟩ t := dite_eq_left h

theorem x_self (i : Fin (r + 1)) (t : F) : x r F i i t = 1 :=
  dite_eq_right (not_not.mpr rfl)

theorem x_add (i j : Fin (r + 1)) (s t : F) : x r F i j s * x r F i j t = x r F i j (s + t) := by
  by_cases h : i = j
  · subst h; simp [x_self]
  · simp only [x_of_ne h]
    exact (TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations _).1 _ s t

theorem x_zero (i j : Fin (r + 1)) : x r F i j 0 = 1 := by
  apply mul_left_cancel (a := x r F i j 0)
  rw [x_add, add_zero, mul_one]

theorem x_neg (i j : Fin (r + 1)) (t : F) : x r F i j (-t) = (x r F i j t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [x_add, neg_add_cancel, x_zero]

/-- A root generator as a homomorphism from the additive group of the field. -/
noncomputable def xHom (i j : Fin (r + 1)) :
    Multiplicative F →* TorusDefectQuotient F (typeASteinbergData r) where
  toFun t := x r F i j t.toAdd
  map_one' := x_zero i j
  map_mul' s t := (x_add i j s.toAdd t.toAdd).symm

theorem xHom_apply (i j : Fin (r + 1)) (t : Multiplicative F) :
    xHom (F := F) i j t = x r F i j t.toAdd := rfl

/-- The commutator relation (B) of the data, available since `r ≠ 1`. -/
theorem rootGenerator_commutator (hr : r ≠ 1) (α β : TypeARoot (r + 1))
    (h : β ≠ (typeASteinbergData r).opposite α) (t u : F) :
    ⁅TorusDefectQuotient.rootGenerator (typeASteinbergData r) α t,
      TorusDefectQuotient.rootGenerator (typeASteinbergData r) β u⁆ =
      (typeASteinbergData r).commutatorProduct
        (TorusDefectQuotient.rootGenerator (typeASteinbergData r)) α β h t u := by
  have H := (TorusDefectQuotient.rootGenerator_satisfiesSteinbergRelations (F := F)
    (typeASteinbergData r)).2
  have hrank : (typeASteinbergData r).rank = .atLeastTwo := ite_eq_right hr
  rw [hrank] at H
  exact H α β h t u

/-- The commutator of consecutive root generators. -/
theorem x_commutator (hr : r ≠ 1) {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (t u : F) : ⁅x r F i j t, x r F j k u⁆ = x r F i k (t * u) := by
  have hne : (⟨(j, k), hjk⟩ : TypeARoot (r + 1)) ≠
      (typeASteinbergData r).opposite ⟨(i, j), hij⟩ := by
    intro he
    apply hik
    have := congrArg (fun γ : TypeARoot (r + 1) => γ.val.2) he
    exact this.symm
  rw [x_of_ne hij, x_of_ne hjk, x_of_ne hik, rootGenerator_commutator hr _ _ hne]
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_left rfl]
  simp [SteinbergCommTerm.parameter]

/-- Root generators whose pairs do not concatenate commute. -/
theorem x_commute (hr : r ≠ 1) {i j k l : Fin (r + 1)} (hjk : j ≠ k) (hli : l ≠ i) (t u : F) :
    Commute (x r F i j t) (x r F k l u) := by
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
  show x r F i j t * x r F k l u = x r F k l u * x r F i j t
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [x_of_ne hij, x_of_ne hkl, rootGenerator_commutator hr _ _ hne]
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_right hjk, dite_eq_right hli]
  simp

theorem conj_x_of_commute (hr : r ≠ 1) {i j k l : Fin (r + 1)} (hjk : j ≠ k) (hli : l ≠ i)
    (t u : F) : MulAut.conj (x r F i j t) (x r F k l u) = x r F k l u := by
  rw [MulAut.conj_apply, (x_commute hr hjk hli t u).eq, mul_inv_cancel_right]

theorem conj_x_consec (hr : r ≠ 1) {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (t u : F) :
    MulAut.conj (x r F i j t) (x r F j k u) = x r F i k (t * u) * x r F j k u := by
  rw [MulAut.conj_apply, ← x_commutator hr hij hjk hik t u, commutatorElement_def]
  group

theorem conj_x_consec' (hr : r ≠ 1) {i j k : Fin (r + 1)} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (t u : F) :
    MulAut.conj (x r F j k u) (x r F i j t) = x r F i k (-(t * u)) * x r F i j t := by
  rw [MulAut.conj_apply, x_neg, ← x_commutator hr hij hjk hik t u, commutatorElement_def]
  group

/-- Three distinct positions exist when `r ≥ 2`. -/
theorem exists_third (hr : r ≠ 1) {i j : Fin (r + 1)} (hij : i ≠ j) :
    ∃ k, k ≠ i ∧ k ≠ j := by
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

/-! ### Weyl words and torus words -/

/-- The Weyl word `x_{ij}(a) x_{ji}(-a⁻¹) x_{ij}(a)`. -/
noncomputable def weyl (r : ℕ) (F : Type*) [Field F] (i j : Fin (r + 1)) (a : Fˣ) :
    TorusDefectQuotient F (typeASteinbergData r) :=
  x r F i j (a : F) * x r F j i (-(a : F)⁻¹) * x r F i j (a : F)

/-- The torus word `w_{ij}(a) w_{ij}(-1)`. -/
noncomputable def tor (r : ℕ) (F : Type*) [Field F] (i j : Fin (r + 1)) (a : Fˣ) :
    TorusDefectQuotient F (typeASteinbergData r) :=
  weyl r F i j a * weyl r F i j (-1)

theorem weyl_neg (i j : Fin (r + 1)) (a : Fˣ) : weyl r F i j (-a) = (weyl r F i j a)⁻¹ := by
  simp [weyl, x_neg, mul_inv_rev, mul_assoc]

theorem weyl_eq {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) :
    weyl r F i j a = TorusDefectQuotient.weylWord (typeASteinbergData r) ⟨(i, j), hij⟩ a := by
  rw [weyl, x_of_ne hij, x_of_ne hij.symm]
  rfl

theorem tor_eq {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) :
    tor r F i j a = TorusDefectQuotient.torusWord (typeASteinbergData r) ⟨(i, j), hij⟩ a := by
  rw [tor, weyl_eq hij, weyl_eq hij]
  rfl

theorem tor_mul {i j : Fin (r + 1)} (hij : i ≠ j) (a b : Fˣ) :
    tor r F i j a * tor r F i j b = tor r F i j (a * b) := by
  rw [tor_eq hij, tor_eq hij, tor_eq hij]
  exact TorusDefectQuotient.rootGenerator_satisfiesTorusRelations _ _ a b

theorem tor_one (i j : Fin (r + 1)) : tor r F i j 1 = 1 := by
  rw [tor, weyl_neg, mul_inv_cancel]

theorem tor_inv {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) :
    (tor r F i j a)⁻¹ = tor r F i j a⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [tor_mul hij, mul_inv_cancel, tor_one])).symm

theorem conj_weyl_of_neg {i j : Fin (r + 1)} {a : Fˣ}
    {y z : TorusDefectQuotient F (typeASteinbergData r)}
    (h : MulAut.conj (weyl r F i j (-a)) y = z) : MulAut.conj (weyl r F i j a) z = y := by
  rw [← h, ← MulAut.mul_apply, ← map_mul, weyl_neg, mul_inv_cancel, map_one, MulAut.one_apply]

theorem conj_tor (i j : Fin (r + 1)) (a : Fˣ) (y : TorusDefectQuotient F (typeASteinbergData r)) :
    MulAut.conj (tor r F i j a) y =
      MulAut.conj (weyl r F i j a) (MulAut.conj (weyl r F i j (-1)) y) := by
  rw [tor, map_mul, MulAut.mul_apply]

section Conjugation

variable (hr : r ≠ 1) {i j k : Fin (r + 1)} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
include hr hij hki hkj

/-- Conjugation by `w_{ij}(a)` sends `x_{ik}(u)` to `x_{jk}(-a⁻¹ u)`. -/
theorem conj_weyl_left (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F i k u) = x r F j k (-(a : F)⁻¹ * u) := by
  have hs : (a : F) * (-(a : F)⁻¹ * u) + u = 0 := by
    rw [← mul_assoc, mul_neg, mul_inv_cancel₀ a.ne_zero]; ring
  simp only [weyl, map_mul, MulAut.mul_apply]
  rw [conj_x_of_commute hr hij.symm hki, conj_x_consec hr hij.symm hki.symm hkj.symm, map_mul,
    conj_x_consec hr hij hkj.symm hki.symm, conj_x_of_commute hr hij.symm hki, mul_assoc,
    (x_commute hr hki hkj _ _).eq, ← mul_assoc, x_add, hs, x_zero, one_mul]

/-- Conjugation by `w_{ij}(a)` sends `x_{kj}(u)` to `x_{ki}(a⁻¹ u)`. -/
theorem conj_weyl_right' (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F k j u) = x r F k i ((a : F)⁻¹ * u) := by
  have hs : -(u * -(a : F)⁻¹) = (a : F)⁻¹ * u := by ring
  have ht : -((a : F)⁻¹ * u * (a : F)) + u = 0 := by
    rw [mul_comm ((a : F)⁻¹) u, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one, neg_add_cancel]
  simp only [weyl, map_mul, MulAut.mul_apply]
  rw [conj_x_of_commute hr hkj.symm hij.symm, conj_x_consec' hr hkj hij.symm hki, map_mul, hs,
    conj_x_consec' hr hki hij hkj, conj_x_of_commute hr hkj.symm hij.symm, mul_assoc,
    (x_commute hr hki.symm hkj.symm _ _).eq, ← mul_assoc, x_add, ht, x_zero, one_mul]

/-- Conjugation by `w_{ij}(a)` sends `x_{jk}(u)` to `x_{ik}(a u)`. -/
theorem conj_weyl_right (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F j k u) = x r F i k ((a : F) * u) := by
  apply conj_weyl_of_neg
  rw [conj_weyl_left hr hij hki hkj]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg]
  field_simp

/-- Conjugation by `w_{ij}(a)` sends `x_{ki}(u)` to `x_{kj}(-a u)`. -/
theorem conj_weyl_left' (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F k i u) = x r F k j (-((a : F) * u)) := by
  apply conj_weyl_of_neg
  rw [conj_weyl_right' hr hij hki hkj]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg]
  field_simp

theorem conj_tor_left (a : Fˣ) (u : F) :
    MulAut.conj (tor r F i j a) (x r F i k u) = x r F i k ((a : F) * u) := by
  rw [conj_tor, conj_weyl_left hr hij hki hkj, conj_weyl_right hr hij hki hkj]
  congr 1
  simp

theorem conj_tor_right (a : Fˣ) (u : F) :
    MulAut.conj (tor r F i j a) (x r F j k u) = x r F j k ((a : F)⁻¹ * u) := by
  rw [conj_tor, conj_weyl_right hr hij hki hkj, conj_weyl_left hr hij hki hkj]
  congr 1
  simp

theorem conj_tor_left' (a : Fˣ) (u : F) :
    MulAut.conj (tor r F i j a) (x r F k i u) = x r F k i ((a : F)⁻¹ * u) := by
  rw [conj_tor, conj_weyl_left' hr hij hki hkj, conj_weyl_right' hr hij hki hkj]
  congr 1
  simp

theorem conj_tor_right' (a : Fˣ) (u : F) :
    MulAut.conj (tor r F i j a) (x r F k j u) = x r F k j ((a : F) * u) := by
  rw [conj_tor, conj_weyl_right' hr hij hki hkj, conj_weyl_left' hr hij hki hkj]
  congr 1
  simp

end Conjugation

/-- Conjugation by a Weyl word fixes root generators at disjoint positions. -/
theorem conj_weyl_disjoint (hr : r ≠ 1) {i j k l : Fin (r + 1)} (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F k l u) = x r F k l u := by
  simp only [weyl, map_mul, MulAut.mul_apply]
  rw [conj_x_of_commute hr hkj.symm hli, conj_x_of_commute hr hki.symm hlj,
    conj_x_of_commute hr hkj.symm hli]

theorem conj_tor_disjoint (hr : r ≠ 1) {i j k l : Fin (r + 1)} (hki : k ≠ i) (hkj : k ≠ j)
    (hli : l ≠ i) (hlj : l ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (tor r F i j a) (x r F k l u) = x r F k l u := by
  rw [conj_tor, conj_weyl_disjoint hr hki hkj hli hlj, conj_weyl_disjoint hr hki hkj hli hlj]

/-- Conjugation of a root generator by its own Weyl word, from the commutator relations. -/
theorem conj_weyl_self (hr : r ≠ 1) {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F i j u) =
      x r F j i (-((a : F)⁻¹ * u * (a : F)⁻¹)) := by
  obtain ⟨k, hki, hkj⟩ := exists_third hr hij
  have hc := x_commutator (F := F) hr hki.symm hkj hij u 1
  rw [mul_one] at hc
  rw [← hc, map_commutatorElement, conj_weyl_left hr hij hki hkj,
    conj_weyl_right' hr hij hki hkj, x_commutator hr hkj.symm hki hij.symm]
  congr 1
  ring

theorem conj_weyl_self' (hr : r ≠ 1) {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (weyl r F i j a) (x r F j i u) = x r F i j (-((a : F) * u * (a : F))) := by
  apply conj_weyl_of_neg
  rw [conj_weyl_self hr hij]
  congr 1
  have := a.ne_zero
  simp only [Units.val_neg]
  field_simp

theorem conj_tor_self (hr : r ≠ 1) {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    MulAut.conj (tor r F i j a) (x r F i j u) = x r F i j ((a : F) ^ 2 * u) := by
  rw [conj_tor, conj_weyl_self hr hij, conj_weyl_self' hr hij]
  congr 1
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one]
  ring

/-- The rank-one relation (B′) for every pair of positions, derived from (A) and (B). -/
theorem weyl_rankOne (hr : r ≠ 1) {i j : Fin (r + 1)} (hij : i ≠ j) (a : Fˣ) (u : F) :
    weyl r F i j a * x r F i j u * weyl r F i j (-a) =
      x r F j i (-((a : F) ^ (-2 : ℤ)) * u) := by
  rw [weyl_neg, ← MulAut.conj_apply, conj_weyl_self hr hij]
  congr 1
  rw [zpow_neg, zpow_two, mul_inv]
  ring

/-! ### Maps induced by injective maps of positions -/

section Embedding

variable {n N : ℕ} {e : Fin (n + 1) → Fin (N + 1)}

theorem commutatorProduct_consec {G : Type*} [Group G] (y : TypeARoot (n + 1) → F → G)
    {i j l : Fin (n + 1)} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h : (⟨(j, l), hjl⟩ : TypeARoot (n + 1)) ≠ (typeASteinbergData n).opposite ⟨(i, j), hij⟩)
    (t u : F) :
    (typeASteinbergData n).commutatorProduct y ⟨(i, j), hij⟩ ⟨(j, l), hjl⟩ h t u =
      y ⟨(i, l), hil⟩ (t * u) := by
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_left rfl]
  simp [SteinbergCommTerm.parameter]

theorem commutatorProduct_rev {G : Type*} [Group G] (y : TypeARoot (n + 1) → F → G)
    {i j k : Fin (n + 1)} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hjk : j ≠ k)
    (h : (⟨(k, i), hki⟩ : TypeARoot (n + 1)) ≠ (typeASteinbergData n).opposite ⟨(i, j), hij⟩)
    (t u : F) :
    (typeASteinbergData n).commutatorProduct y ⟨(i, j), hij⟩ ⟨(k, i), hki⟩ h t u =
      y ⟨(k, j), hkj⟩ (-(t * u)) := by
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_right hjk, dite_eq_left rfl]
  simp [SteinbergCommTerm.parameter]

theorem commutatorProduct_disjoint {G : Type*} [Group G] (y : TypeARoot (n + 1) → F → G)
    {i j k l : Fin (n + 1)} (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hli : l ≠ i)
    (h : (⟨(k, l), hkl⟩ : TypeARoot (n + 1)) ≠ (typeASteinbergData n).opposite ⟨(i, j), hij⟩)
    (t u : F) :
    (typeASteinbergData n).commutatorProduct y ⟨(i, j), hij⟩ ⟨(k, l), hkl⟩ h t u = 1 := by
  unfold SteinbergPresentationData.commutatorProduct typeASteinbergData
  dsimp only
  rw [dite_eq_right hjk, dite_eq_right hli]
  simp

/-- The image of a root under an injective map of positions. -/
def embedRoot (he : Function.Injective e) (α : TypeARoot (n + 1)) : TypeARoot (N + 1) :=
  ⟨(e α.val.1, e α.val.2), he.ne α.property⟩

theorem embed_satisfiesSteinberg (hN : N ≠ 1) (he : Function.Injective e) :
    (typeASteinbergData n).SatisfiesSteinbergRelations
      (fun α t => TorusDefectQuotient.rootGenerator (F := F) (typeASteinbergData N)
        (embedRoot he α) t) := by
  have hx (α : TypeARoot (n + 1)) (t : F) :
      TorusDefectQuotient.rootGenerator (typeASteinbergData N) (embedRoot he α) t =
        x N F (e α.val.1) (e α.val.2) t :=
    (x_of_ne (he.ne α.property) t).symm
  simp only [hx]
  refine ⟨fun α s t => x_add _ _ s t, ?_⟩
  change match (if n = 1 then SteinbergRank.one else .atLeastTwo) with
    | .one => _
    | .atLeastTwo => _
  split
  · intro α a u
    exact weyl_rankOne hN (he.ne α.property) a u
  · intro α β hαβ t u
    obtain ⟨⟨i, j⟩, hij⟩ := α
    obtain ⟨⟨k, l⟩, hkl⟩ := β
    change i ≠ j at hij
    change k ≠ l at hkl
    show ⁅x N F (e i) (e j) t, x N F (e k) (e l) u⁆ = _
    by_cases hm : j = k
    · subst k
      have hil : i ≠ l := by
        rintro rfl
        exact hαβ rfl
      rw [commutatorProduct_consec _ hij hkl hil,
        x_commutator hN (he.ne hij) (he.ne hkl) (he.ne hil)]
    · by_cases hn : l = i
      · subst l
        have hkj : k ≠ j := fun h => hm h.symm
        rw [commutatorProduct_rev _ hij hkl hkj hm, ← commutatorElement_inv,
          x_commutator hN (he.ne hkl) (he.ne hij) (he.ne hkj), ← x_neg, mul_comm]
      · rw [commutatorProduct_disjoint _ hij hkl hm hn]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (x_commute hN (he.ne hm) (he.ne hn) t u).eq

theorem embed_satisfiesTorus (he : Function.Injective e) :
    (typeASteinbergData n).SatisfiesTorusRelations
      (fun α t => TorusDefectQuotient.rootGenerator (F := F) (typeASteinbergData N)
        (embedRoot he α) t) :=
  fun α a b =>
    TorusDefectQuotient.rootGenerator_satisfiesTorusRelations (typeASteinbergData N)
      (embedRoot he α) a b

/-- The homomorphism of torus-defect quotients induced by an injective map of positions. -/
noncomputable def embed (hN : N ≠ 1) (he : Function.Injective e) :
    TorusDefectQuotient F (typeASteinbergData n) →* TorusDefectQuotient F (typeASteinbergData N) :=
  TorusDefectQuotient.evaluate _ _ (embed_satisfiesSteinberg hN he) (embed_satisfiesTorus he)

theorem embed_rootGenerator (hN : N ≠ 1) (he : Function.Injective e) (α : TypeARoot (n + 1))
    (t : F) :
    embed hN he (TorusDefectQuotient.rootGenerator _ α t) = x N F (e α.val.1) (e α.val.2) t := by
  rw [embed, TorusDefectQuotient.evaluate_rootGenerator]
  exact (x_of_ne (he.ne α.property) t).symm

theorem embed_x (hN : N ≠ 1) (he : Function.Injective e) (i j : Fin (n + 1)) (t : F) :
    embed hN he (x n F i j t) = x N F (e i) (e j) t := by
  by_cases hij : i = j
  · subst hij; rw [x_self, x_self, map_one]
  · rw [x_of_ne hij, embed_rootGenerator]

theorem embed_weyl (hN : N ≠ 1) (he : Function.Injective e) (i j : Fin (n + 1)) (a : Fˣ) :
    embed (F := F) hN he (weyl n F i j a) = weyl N F (e i) (e j) a := by
  simp only [weyl, map_mul, embed_x]

theorem embed_tor (hN : N ≠ 1) (he : Function.Injective e) (i j : Fin (n + 1)) (a : Fˣ) :
    embed (F := F) hN he (tor n F i j a) = tor N F (e i) (e j) a := by
  simp only [tor, map_mul, embed_weyl]

end Embedding

end Langlands.Covering.BrylinskiDeligne.TypeAHigherRank
