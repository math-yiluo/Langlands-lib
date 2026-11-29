import Langlands.Covering.KazhdanPatterson.MonomialLift
import Langlands.Covering.KazhdanPatterson.WeylWordIndependence
import Langlands.Group.CoxeterOfExchange
import Langlands.Group.GL.UpperBruhatBoundaryProof
import Mathlib.Data.Nat.Prime.Basic

/-! # The type A Coxeter system and reduced Weyl lifts -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutationInversionCount permutationInversionCount_one)
open GeneralLinear.UpperBruhatBoundary (permutationInversionCount_lt_mul_swap)

variable {r : ℕ}

local notation "inversions" => permutationInversionCount (r + 1)

private theorem simpleSwap_mul_self (i : Fin r) : simpleSwap i * simpleSwap i = 1 :=
  Equiv.swap_mul_self _ _

private theorem simpleSwap_ne_of_lt {i j : Fin r} (hij : i < j) :
    simpleSwap i ≠ simpleSwap j := by
  intro h
  have hij' : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
  have hj₁ : i.castSucc ≠ j.castSucc := hij'.ne
  have hj₂ : i.castSucc ≠ j.succ := (hij'.trans Fin.castSucc_lt_succ).ne
  have he := congrArg (fun w : Equiv.Perm (Fin (r + 1)) => w i.castSucc) h
  simp only [simpleSwap, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hj₁ hj₂] at he
  exact (Fin.castSucc_lt_succ (i := i)).ne he.symm

private theorem simpleSwap_injective : Function.Injective (simpleSwap (r := r)) := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (simpleSwap_ne_of_lt hij he).elim
  · exact hij
  · exact (simpleSwap_ne_of_lt hji he.symm).elim

private theorem inversionCount_mul_simpleSwap_le (w : Equiv.Perm (Fin (r + 1))) (i : Fin r) :
    inversions (w * simpleSwap i) ≤ inversions w + 1 := by
  have hword : (((weylReducedWord w ++ [i]).map simpleSwap).prod) = w * simpleSwap i := by
    simp [weylReducedWord_prod]
  simpa [weylReducedWord_length_eq_inversionCount] using weylReducedWord_length_le hword

private theorem inversionCount_lt_mul_simpleSwap (w : Equiv.Perm (Fin (r + 1))) (i : Fin r)
    (h : w i.castSucc < w i.succ) : inversions w < inversions (w * simpleSwap i) :=
  permutationInversionCount_lt_mul_swap w Fin.castSucc_lt_succ h

private theorem inversionCount_mul_simpleSwap_lt (w : Equiv.Perm (Fin (r + 1))) (i : Fin r)
    (h : w i.succ < w i.castSucc) : inversions (w * simpleSwap i) < inversions w := by
  have h' : (w * simpleSwap i) i.castSucc < (w * simpleSwap i) i.succ := by
    simpa [simpleSwap, Equiv.Perm.mul_apply] using h
  simpa [mul_assoc, simpleSwap_mul_self] using
    inversionCount_lt_mul_simpleSwap (w * simpleSwap i) i h'

private theorem inversionCount_mul_simpleSwap (w : Equiv.Perm (Fin (r + 1))) (i : Fin r) :
    inversions (w * simpleSwap i) = inversions w + 1 ∨
      inversions (w * simpleSwap i) + 1 = inversions w := by
  have hle := inversionCount_mul_simpleSwap_le w i
  have hge := inversionCount_mul_simpleSwap_le (w * simpleSwap i) i
  rw [mul_assoc, simpleSwap_mul_self, mul_one] at hge
  rcases lt_or_gt_of_ne (w.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) with h | h
  · have hlt := inversionCount_lt_mul_simpleSwap w i h
    exact Or.inl (by omega)
  · have hlt := inversionCount_mul_simpleSwap_lt w i h
    exact Or.inr (by omega)

private theorem endpoints_of_simpleSwap_reverses {i : Fin r} {a b : Fin (r + 1)}
    (hab : a < b) (h : simpleSwap i b < simpleSwap i a) :
    a = i.castSucc ∧ b = i.succ := by
  have hstep : (i.succ : ℕ) = (i.castSucc : ℕ) + 1 := rfl
  simp only [simpleSwap, Equiv.swap_apply_def] at h
  split_ifs at h <;> omega

private theorem simpleSwap_rightExchange_aux (z : List (Fin r)) (i : Fin r)
    (h : (z.map simpleSwap).prod i.succ < (z.map simpleSwap).prod i.castSucc) :
    ∃ k < z.length, (z.map simpleSwap).prod * simpleSwap i = ((z.eraseIdx k).map simpleSwap).prod := by
  induction z with
  | nil =>
    exact (Fin.castSucc_lt_succ (i := i)).not_gt h |>.elim
  | cons j z ih =>
    let w := (z.map simpleSwap).prod
    change simpleSwap j (w i.succ) < simpleSwap j (w i.castSucc) at h
    by_cases hd : w i.succ < w i.castSucc
    · obtain ⟨k, hk, hk'⟩ := ih hd
      refine ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
      simp only [List.map_cons, List.prod_cons, List.eraseIdx_cons_succ, mul_assoc, hk']
    · have ha : w i.castSucc < w i.succ :=
        (le_of_not_gt hd).lt_of_ne (w.injective.ne (Fin.castSucc_lt_succ (i := i)).ne)
      obtain ⟨ha', hb'⟩ := endpoints_of_simpleSwap_reverses ha h
      have he : w * simpleSwap i = simpleSwap j * w := by
        rw [simpleSwap, Equiv.mul_swap_eq_swap_mul, ha', hb', simpleSwap]
      refine ⟨0, Nat.zero_lt_succ z.length, ?_⟩
      change (simpleSwap j * w) * simpleSwap i = w
      rw [mul_assoc, he, ← mul_assoc, simpleSwap_mul_self, one_mul]

private theorem simpleSwap_rightExchange (z : List (Fin r)) (i : Fin r)
    (h : inversions ((z.map simpleSwap).prod * simpleSwap i) < inversions (z.map simpleSwap).prod) :
    ∃ k < z.length, (z.map simpleSwap).prod * simpleSwap i = ((z.eraseIdx k).map simpleSwap).prod := by
  let w := (z.map simpleSwap).prod
  apply simpleSwap_rightExchange_aux
  rcases lt_or_gt_of_ne (w.injective.ne (Fin.castSucc_lt_succ (i := i)).ne) with ha | ha
  · exact (h.not_gt (inversionCount_lt_mul_simpleSwap w i ha)).elim
  · exact ha

private theorem simpleSwap_braid_of_adjacent {i j : Fin r} (hij : (i : ℕ) + 1 = j) :
    simpleSwap i * simpleSwap j * simpleSwap i = simpleSwap j * simpleSwap i * simpleSwap j := by
  have hc : i.succ = j.castSucc := Fin.ext hij
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hj : i.succ < j.succ := hc ▸ Fin.castSucc_lt_succ (i := j)
  have h₁ : simpleSwap i j.castSucc = i.castSucc := by
    rw [← hc, simpleSwap, Equiv.swap_apply_right]
  have h₂ : simpleSwap i j.succ = j.succ :=
    Equiv.swap_apply_of_ne_of_ne (hi.trans hj).ne.symm hj.ne.symm
  have h₃ : simpleSwap j i.castSucc = i.castSucc := by
    apply Equiv.swap_apply_of_ne_of_ne (b := j.succ) _ (hi.trans hj).ne
    rw [← hc]
    exact hi.ne
  have h₄ : simpleSwap j i.succ = j.succ := by
    rw [hc, simpleSwap, Equiv.swap_apply_left]
  calc
    _ = Equiv.swap (simpleSwap i j.castSucc) (simpleSwap i j.succ) := by
      simp only [Equiv.swap_apply_apply, simpleSwap, Equiv.swap_inv]
    _ = Equiv.swap (simpleSwap j i.castSucc) (simpleSwap j i.succ) := by rw [h₁, h₂, h₃, h₄]
    _ = _ := by
      simp only [Equiv.swap_apply_apply, simpleSwap, Equiv.swap_inv]

private theorem simpleSwap_commute_of_separated {i j : Fin r} (hij : (i : ℕ) + 1 < j) :
    Commute (simpleSwap i) (simpleSwap j) := by
  apply Equiv.Perm.Disjoint.commute
  apply Equiv.Perm.disjoint_swap_swap
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hm : i.succ < j.castSucc := hij
  have hj : j.castSucc < j.succ := Fin.castSucc_lt_succ
  simp [hi.ne, hm.ne, hj.ne, (hi.trans hm).ne, (hm.trans hj).ne, ((hi.trans hm).trans hj).ne]

private theorem orderOf_simpleSwap_mul_of_lt {i j : Fin r} (hij : i < j) :
    orderOf (simpleSwap i * simpleSwap j) = if (i : ℕ) + 1 = j then 3 else 2 := by
  have hnontrivial : orderOf (simpleSwap i * simpleSwap j) ≠ 1 := by
    intro h
    have hmul := orderOf_eq_one_iff.mp h
    apply simpleSwap_ne_of_lt hij
    calc
      simpleSwap i = (simpleSwap i * simpleSwap j) * simpleSwap j := by
        rw [mul_assoc, simpleSwap_mul_self, mul_one]
      _ = simpleSwap j := by rw [hmul, one_mul]
  by_cases ha : (i : ℕ) + 1 = j
  · rw [ite_eq_left ha]
    have hp : (simpleSwap i * simpleSwap j) ^ 3 = 1 := calc
      _ = (simpleSwap i * simpleSwap j * simpleSwap i) *
          (simpleSwap j * simpleSwap i * simpleSwap j) := by simp [pow_succ, mul_assoc]
      _ = 1 := by
        rw [simpleSwap_braid_of_adjacent ha]
        simp [mul_assoc, simpleSwap]
    exact ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one hp)).resolve_left hnontrivial
  · rw [ite_eq_right ha]
    have hcomm := simpleSwap_commute_of_separated (i := i) (j := j) (by omega)
    have hp : (simpleSwap i * simpleSwap j) ^ 2 = 1 := by
      rw [hcomm.mul_pow, pow_two, pow_two, simpleSwap_mul_self, simpleSwap_mul_self, one_mul]
    exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hp)).resolve_left hnontrivial

/-- Orders of products of adjacent transpositions give the type A Coxeter matrix. -/
theorem orderOf_simpleSwap_mul (i j : Fin r) :
    orderOf (simpleSwap i * simpleSwap j) = (CoxeterMatrix.A r) i j := by
  have hforward {i j : Fin r} (hij : i < j) :
      orderOf (simpleSwap i * simpleSwap j) = (CoxeterMatrix.A r) i j := by
    have hnot : ¬ (j : ℕ) + 1 = i := by omega
    change _ = if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2
    simpa [hij.ne, hnot] using orderOf_simpleSwap_mul_of_lt hij
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hforward hij
  · rw [simpleSwap_mul_self, orderOf_one, CoxeterMatrix.diagonal]
  · have hsymm : orderOf (simpleSwap i * simpleSwap j) = orderOf (simpleSwap j * simpleSwap i) := by
      rw [← orderOf_inv (x := simpleSwap i * simpleSwap j), mul_inv_rev]
      simp only [simpleSwap, Equiv.swap_inv]
    exact hsymm.trans ((hforward hji).trans ((CoxeterMatrix.A r).symmetric j i))

private theorem exists_typeAWeylCoxeterSystem (r : ℕ) :
    ∃ cs : CoxeterSystem (CoxeterMatrix.A r) (Equiv.Perm (Fin (r + 1))),
      (∀ i, cs.simple i = simpleSwap i) ∧ ∀ w, cs.length w = permutationInversionCount (r + 1) w := by
  obtain ⟨C, cs, hC, hs, hl⟩ := Langlands.Group.exists_coxeterSystem_of_exchange
    (simpleSwap (r := r)) (permutationInversionCount (r + 1))
    simpleSwap_mul_self simpleSwap_injective (permutationInversionCount_one _)
    inversionCount_mul_simpleSwap simpleSwap_rightExchange
    (fun w => ⟨weylReducedWord w, weylReducedWord_prod w⟩)
  have he : C = CoxeterMatrix.A r := by
    ext i j
    exact (hC i j).trans (orderOf_simpleSwap_mul i j)
  subst C
  exact ⟨cs, hs, hl⟩

/-- The type A Coxeter system on the actual permutation group of `Fin (r + 1)`. -/
noncomputable def typeAWeylCoxeterSystem (r : ℕ) :
    CoxeterSystem (CoxeterMatrix.A r) (Equiv.Perm (Fin (r + 1))) :=
  (exists_typeAWeylCoxeterSystem r).choose

@[simp]
theorem typeAWeylCoxeterSystem_simple (i : Fin r) :
    (typeAWeylCoxeterSystem r).simple i = simpleSwap i :=
  (exists_typeAWeylCoxeterSystem r).choose_spec.1 i

theorem typeAWeylCoxeterSystem_length (w : Equiv.Perm (Fin (r + 1))) :
    (typeAWeylCoxeterSystem r).length w = inversions w :=
  (exists_typeAWeylCoxeterSystem r).choose_spec.2 w

variable {M : Type*} [Monoid M]

/-- Commutation on separated indices and length-three braids on neighboring indices
are the braid relations for the adjacent transpositions. -/
theorem satisfiesBraidRelations_simpleSwap (t : Fin r → M)
    (separated : ∀ (i j : Fin r), (i : ℕ) + 1 < j → Commute (t i) (t j))
    (adjacent : ∀ (i j : Fin r), (i : ℕ) + 1 = j → t i * t j * t i = t j * t i * t j) :
    Langlands.Group.SatisfiesBraidRelations simpleSwap t := by
  have hforward {i j : Fin r} (hij : i < j) :
      ((CoxeterSystem.alternatingWord i j (orderOf (simpleSwap i * simpleSwap j))).map t).prod =
        ((CoxeterSystem.alternatingWord j i (orderOf (simpleSwap i * simpleSwap j))).map t).prod := by
    rw [orderOf_simpleSwap_mul_of_lt hij]
    by_cases ha : (i : ℕ) + 1 = j
    · rw [ite_eq_left ha]
      simpa [CoxeterSystem.alternatingWord, List.concat_eq_append, mul_assoc] using
        (adjacent i j ha).symm
    · rw [ite_eq_right ha]
      simpa [CoxeterSystem.alternatingWord, List.concat_eq_append] using
        (separated i j (by omega)).eq
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hforward hij
  · rfl
  · rw [orderOf_simpleSwap_mul, (CoxeterMatrix.A r).symmetric i j, ← orderOf_simpleSwap_mul]
    exact (hforward hji).symm

namespace MonomialLiftData

variable {F W : Type*} [Field F] [Group W]
  {q : W →* Matrix.SpecialLinearGroup (Fin (r + 1)) F} (L : MonomialLiftData q)

/-- A reduced expression evaluates to the canonical Weyl lift when the simple lifts
satisfy the braid relations. -/
theorem simpleWeylLiftWord_eq_weylLift (braid : Langlands.Group.SatisfiesBraidRelations simpleSwap
    L.simpleWeyl) {w : Equiv.Perm (Fin (r + 1))} {z : List (Fin r)}
    (hprod : (z.map simpleSwap).prod = w) (hlen : z.length = inversions w) :
    (z.map L.simpleWeyl).prod = L.weylLift w := by
  apply Langlands.Group.wordProd_eq_of_exchange_of_braid
    simpleSwap (permutationInversionCount (r + 1)) simpleSwap_mul_self simpleSwap_injective
    (permutationInversionCount_one _) inversionCount_mul_simpleSwap simpleSwap_rightExchange
    (fun w => ⟨weylReducedWord w, weylReducedWord_prod w⟩) braid
  · rw [hprod, hlen]
  · rw [weylReducedWord_prod, weylReducedWord_length_eq_inversionCount]
  · rw [hprod, weylReducedWord_prod]

theorem weylLift_simpleSwap (braid : Langlands.Group.SatisfiesBraidRelations simpleSwap
    L.simpleWeyl) (i : Fin r) : L.weylLift (simpleSwap i) = L.simpleWeyl i := by
  have hlen : inversions (simpleSwap i) = 1 := by
    rw [← typeAWeylCoxeterSystem_length, ← typeAWeylCoxeterSystem_simple, CoxeterSystem.length_simple]
  simpa using (L.simpleWeylLiftWord_eq_weylLift braid (z := [i]) (by simp) (by simpa using hlen.symm)).symm

/-- The lifted section is multiplicative on pairs with additive Weyl length. -/
theorem weylLift_mul_of_length_add (braid : Langlands.Group.SatisfiesBraidRelations simpleSwap
    L.simpleWeyl) (w v : Equiv.Perm (Fin (r + 1)))
    (hlen : inversions (w * v) = inversions w + inversions v) :
    L.weylLift (w * v) = L.weylLift w * L.weylLift v := by
  have h := L.simpleWeylLiftWord_eq_weylLift braid (z := weylReducedWord w ++ weylReducedWord v)
    (w := w * v) (by simp [weylReducedWord_prod])
    (by simp [weylReducedWord_length_eq_inversionCount, hlen])
  simpa only [List.map_append, List.prod_append, weylLift] using h.symm

end MonomialLiftData

end Langlands.KazhdanPatterson
