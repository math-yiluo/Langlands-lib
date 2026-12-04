import Langlands.Covering.KazhdanPatterson.MatsumotoTorus

/-!
# Matsumoto's Weyl set

Points of the Weyl set `WSet c m` are pairs `(h, σ)` of an element `h` of the torus extension
`TorusExt c (m + 1)` and a permutation `σ`; such a pair stands for the monomial matrix
`diag(h) N_σ`, where `N_σ` is the signed permutation matrix of `σ`. Instead of the group `W` of
Milnor, *Introduction to Algebraic K-Theory*, §12 (printed pp. 110–112), we only use the
operations on this set that model multiplication by the generators:

* `lmul k` and `rmul k`: multiplication by `k` on the left and on the right;
* `lrefl i` and `rrefl j`: multiplication by the lift of the signed simple reflection on the left
  and on the right.

The signed simple reflection is `N_i = N_{s_i}`, whose block in rows and columns `i, i + 1` is
`[[0, -1], [1, 0]]`. In Milnor's notation (§12, printed p. 114, and Lemma 9.1), `m_α(u)` has the
block `[[0, u], [-u⁻¹, 0]]`, so this is `m_α(-1) = m_α(1)⁻¹`; the same matrix is used for the left
and for the right action. Milnor instead defines `η_α` with `m_α(1)` on the left and `η*_β` with
`m_β(-1)` on the right (§12, printed pp. 116 and 118).

The operations `Lop` and `Rop` describe how the second coordinate of a point of Matsumoto's set
changes under the left and right action of `N_i`; they are the analogues of the second
coordinates in Milnor's `η_α` and `η*_β` for these representatives. The field element `u`
(resp. `v`) is the superdiagonal entry of the left (resp. right) unipotent factor in a Bruhat
decomposition. The core identity `Lop_Rop` is the form of the computation of Milnor's
Lemma 12.10 for these representatives: the left and right actions commute. Its only
nontrivial instance uses the Steinberg relation.
-/

noncomputable section

open scoped Classical

namespace Langlands.KazhdanPatterson.Matsumoto

open KTheory Equiv TorusExt

universe u v

variable {F : Type u} [Field F] {A : Type v} [CommGroup A]

variable (c : SteinbergSymbol F A) (m : ℕ)

/-- Matsumoto's Weyl set. -/
abbrev WSet := TorusExt c (m + 1) × Perm (Fin (m + 1))

variable {c m}

/-- Left multiplication by an element of the torus extension. -/
def lmul (k : TorusExt c (m + 1)) (w : WSet c m) : WSet c m := (k * w.1, w.2)

/-- Right multiplication by an element of the torus extension. -/
def rmul (k : TorusExt c (m + 1)) (w : WSet c m) : WSet c m := (w.1 * torusAct c w.2 k, w.2)

/-- `σ⁻¹` inverts the simple root `i`. -/
def LInv (i : Fin m) (σ : Perm (Fin (m + 1))) : Prop := σ.symm i.succ < σ.symm i.castSucc

/-- `σ` inverts the simple root `j`. -/
def RInv (j : Fin m) (σ : Perm (Fin (m + 1))) : Prop := σ j.succ < σ j.castSucc

instance (i : Fin m) (σ : Perm (Fin (m + 1))) : Decidable (LInv i σ) := by
  unfold LInv; infer_instance

instance (j : Fin m) (σ : Perm (Fin (m + 1))) : Decidable (RInv j σ) := by
  unfold RInv; infer_instance

/-- Left multiplication by the lift of the signed simple reflection `N_i`. -/
def lrefl (i : Fin m) (w : WSet c m) : WSet c m :=
  (torusAct c (simpleSwap i) w.1 * (if LInv i w.2 then htil c i else 1), simpleSwap i * w.2)

/-- Right multiplication by the lift of the signed simple reflection `N_j`. -/
def rrefl (j : Fin m) (w : WSet c m) : WSet c m :=
  (w.1 * (if RInv j w.2 then torusAct c (w.2 * simpleSwap j) (htil c j) else 1),
    w.2 * simpleSwap j)

/-- The torus element `(d_i(z⁻¹), c(-1, z))` produced by a left reflection. -/
def ell (i : Fin m) (z : Fˣ) : TorusExt c (m + 1) := ⟨dpair i z⁻¹, sy c (-1) z⟩

/-- The torus element `(d_j(z), c(-1, z))` produced by a right reflection. -/
def arr (j : Fin m) (z : Fˣ) : TorusExt c (m + 1) := ⟨dpair j z, sy c (-1) z⟩

/-- The second coordinate after the left action of the simple reflection `i`, when the left
unipotent factor has superdiagonal entry `u` in position `i`. -/
def Lop (i : Fin m) (w : WSet c m) (u : F) : WSet c m :=
  if h : LInv i w.2 ∧ u ≠ 0 then lmul (ell i (Units.mk0 u h.2)) w else lrefl i w

/-- The second coordinate after the right action of the simple reflection `j`, when the right
unipotent factor has superdiagonal entry `v` in position `j`. -/
def Rop (j : Fin m) (w : WSet c m) (v : F) : WSet c m :=
  if h : RInv j w.2 ∧ v ≠ 0 then rmul (arr j (Units.mk0 v h.2)) w else rrefl j w

/-- The nonzero entry in column `k` of the monomial matrix `diag(h) N_σ`. -/
def colScal (w : WSet c m) (k : Fin (m + 1)) : Fˣ := w.1.d (w.2 k) * colSign w.2 k

/-- The change of the right superdiagonal entry `j` under the left action of the simple
reflection `i`. -/
def deltaL (i j : Fin m) (w : WSet c m) (u : F) : F :=
  if LInv i w.2 then
    (if u ≠ 0 ∧ w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc then
      u⁻¹ * ((colScal w j.succ / colScal w j.castSucc : Fˣ) : F) else 0)
  else
    (if w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ then
      u * ((colScal w j.succ / colScal w j.castSucc : Fˣ) : F) else 0)

/-- The change of the left superdiagonal entry `i` under the right action of the simple
reflection `j`. -/
def deltaR (i j : Fin m) (w : WSet c m) (v : F) : F :=
  if RInv j w.2 then
    (if v ≠ 0 ∧ w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc then
      v⁻¹ * ((colScal w j.succ / colScal w j.castSucc : Fˣ) : F) else 0)
  else
    (if w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ then
      v * ((colScal w j.castSucc / colScal w j.succ : Fˣ) : F) else 0)

/-- The left superdiagonal entry `i` after the left action of the simple reflection `i`. -/
def rhoL (i : Fin m) (w : WSet c m) (u : F) : F := if LInv i w.2 ∧ u ≠ 0 then -u⁻¹ else 0

/-- The right superdiagonal entry `j` after the right action of the simple reflection `j`. -/
def rhoR (j : Fin m) (w : WSet c m) (v : F) : F := if RInv j w.2 ∧ v ≠ 0 then -v⁻¹ else 0

/-! ### Associativity -/

@[simp] theorem lmul_fst (k : TorusExt c (m + 1)) (w : WSet c m) : (lmul k w).1 = k * w.1 := rfl
@[simp] theorem lmul_snd (k : TorusExt c (m + 1)) (w : WSet c m) : (lmul k w).2 = w.2 := rfl
@[simp] theorem rmul_fst (k : TorusExt c (m + 1)) (w : WSet c m) :
    (rmul k w).1 = w.1 * torusAct c w.2 k := rfl
@[simp] theorem rmul_snd (k : TorusExt c (m + 1)) (w : WSet c m) : (rmul k w).2 = w.2 := rfl
@[simp] theorem lrefl_snd (i : Fin m) (w : WSet c m) : (lrefl i w).2 = simpleSwap i * w.2 := rfl
@[simp] theorem rrefl_snd (j : Fin m) (w : WSet c m) : (rrefl j w).2 = w.2 * simpleSwap j := rfl

theorem lmul_lmul (k k' : TorusExt c (m + 1)) (w : WSet c m) :
    lmul k (lmul k' w) = lmul (k * k') w := by
  simp [lmul, mul_assoc]

theorem rmul_rmul (k k' : TorusExt c (m + 1)) (w : WSet c m) :
    rmul k (rmul k' w) = rmul (k' * k) w := by
  simp [rmul, mul_assoc]

@[simp] theorem lmul_one (w : WSet c m) : lmul 1 w = w := by simp [lmul]

@[simp] theorem rmul_one (w : WSet c m) : rmul 1 w = w := by simp [rmul]

theorem lmul_rmul (k k' : TorusExt c (m + 1)) (w : WSet c m) :
    lmul k (rmul k' w) = rmul k' (lmul k w) := by
  simp [lmul, rmul, mul_assoc]

theorem rrefl_lmul (j : Fin m) (k : TorusExt c (m + 1)) (w : WSet c m) :
    rrefl j (lmul k w) = lmul k (rrefl j w) := by
  simp only [rrefl, lmul, mul_assoc]
  rfl

theorem Lop_pos {i : Fin m} {w : WSet c m} {u : F} (h : LInv i w.2) (hu : u ≠ 0) :
    Lop i w u = lmul (ell i (Units.mk0 u hu)) w := dite_eq_left ⟨h, hu⟩

theorem Lop_neg {i : Fin m} {w : WSet c m} {u : F} (h : ¬(LInv i w.2 ∧ u ≠ 0)) :
    Lop i w u = lrefl i w := dite_eq_right h

theorem Rop_pos {j : Fin m} {w : WSet c m} {v : F} (h : RInv j w.2) (hv : v ≠ 0) :
    Rop j w v = rmul (arr j (Units.mk0 v hv)) w := dite_eq_left ⟨h, hv⟩

theorem Rop_neg {j : Fin m} {w : WSet c m} {v : F} (h : ¬(RInv j w.2 ∧ v ≠ 0)) :
    Rop j w v = rrefl j w := dite_eq_right h

/-- The composition law `torusAct_simpleSwap_comp` stated with `LInv`. -/
theorem torusAct_simpleSwap_comp' (i : Fin m) (σ : Perm (Fin (m + 1)))
    (x : TorusExt c (m + 1)) :
    torusAct c (simpleSwap i) (torusAct c σ x) =
      if LInv i σ then htil c i * torusAct c (simpleSwap i * σ) x * (htil c i)⁻¹
      else torusAct c (simpleSwap i * σ) x :=
  torusAct_simpleSwap_comp i σ x

theorem lrefl_rmul (i : Fin m) (k : TorusExt c (m + 1)) (w : WSet c m) :
    lrefl i (rmul k w) = rmul k (lrefl i w) := by
  simp only [lrefl, rmul, map_mul, torusAct_simpleSwap_comp', Prod.mk.injEq, and_true]
  by_cases h : LInv i w.2
  · simp only [h, ite_true]; group
  · simp only [h, ite_false, mul_one]

theorem Lop_rmul (i : Fin m) (k : TorusExt c (m + 1)) (w : WSet c m) (u : F) :
    Lop i (rmul k w) u = rmul k (Lop i w u) := by
  by_cases h : LInv i w.2 ∧ u ≠ 0
  · rw [Lop_pos (w := rmul k w) h.1 h.2, Lop_pos h.1 h.2]
    exact lmul_rmul _ _ _
  · rw [Lop_neg (w := rmul k w) h, Lop_neg h]
    exact lrefl_rmul _ _ _

theorem Rop_lmul (j : Fin m) (k : TorusExt c (m + 1)) (w : WSet c m) (v : F) :
    Rop j (lmul k w) v = lmul k (Rop j w v) := by
  by_cases h : RInv j w.2 ∧ v ≠ 0
  · rw [Rop_pos (w := lmul k w) h.1 h.2, Rop_pos h.1 h.2]
    exact (lmul_rmul _ _ _).symm
  · rw [Rop_neg (w := lmul k w) h, Rop_neg h]
    exact rrefl_lmul _ _ _

/-! ### The generic case of the commutation -/

theorem symm_mul_simpleSwap (σ : Perm (Fin (m + 1))) (j : Fin m) (x : Fin (m + 1)) :
    (σ * simpleSwap j).symm x = simpleSwap j (σ.symm x) := by
  show (simpleSwap j).symm (σ.symm x) = _
  rw [simpleSwap_symm]

theorem LInv_mul_simpleSwap {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h₁ : ¬(σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ))
    (h₂ : ¬(σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc)) :
    LInv i (σ * simpleSwap j) ↔ LInv i σ := by
  unfold LInv
  rw [symm_mul_simpleSwap, symm_mul_simpleSwap]
  have hne : σ.symm i.castSucc ≠ σ.symm i.succ := σ.symm.injective.ne (castSucc_ne_succ i)
  rw [simpleSwap_lt_iff j hne]
  have hD : ¬((σ.symm i.succ = j.succ ∧ σ.symm i.castSucc = j.castSucc) ∨
      (σ.symm i.succ = j.castSucc ∧ σ.symm i.castSucc = j.succ)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h₁ ⟨σ.eq_symm_apply.mp hb.symm, σ.eq_symm_apply.mp ha.symm⟩
    · exact h₂ ⟨σ.eq_symm_apply.mp ha.symm, σ.eq_symm_apply.mp hb.symm⟩
  simp [hD]

theorem RInv_simpleSwap_mul {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h₁ : ¬(σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ))
    (h₂ : ¬(σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc)) :
    RInv j (simpleSwap i * σ) ↔ RInv j σ := by
  unfold RInv
  rw [Perm.mul_apply, Perm.mul_apply]
  have hne : σ j.castSucc ≠ σ j.succ := σ.injective.ne (castSucc_ne_succ j)
  rw [simpleSwap_lt_iff i hne]
  have hD : ¬((σ j.succ = i.succ ∧ σ j.castSucc = i.castSucc) ∨
      (σ j.succ = i.castSucc ∧ σ j.castSucc = i.succ)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact h₁ ⟨hb, ha⟩
    · exact h₂ ⟨hb, ha⟩
  simp [hD]

theorem lrefl_rrefl_generic {i j : Fin m} (w : WSet c m)
    (h₁ : ¬(w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ))
    (h₂ : ¬(w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc)) :
    lrefl i (rrefl j w) = rrefl j (lrefl i w) := by
  have hL := LInv_mul_simpleSwap h₁ h₂
  have hR := RInv_simpleSwap_mul h₁ h₂
  simp only [lrefl, rrefl, map_mul, Prod.mk.injEq, mul_assoc, and_true]
  simp only [hL, hR]
  by_cases hr : RInv j w.2
  · simp only [hr, ite_true, torusAct_simpleSwap_comp', hL]
    by_cases hl : LInv i w.2
    · simp only [hl, ite_true]
      group
    · simp only [hl, ite_false, mul_one, one_mul]
  · simp only [hr, ite_false, map_one, one_mul, mul_one]

theorem Lop_Rop_generic {i j : Fin m} (w : WSet c m) (u v : F)
    (h₁ : ¬(w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ))
    (h₂ : ¬(w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc)) :
    Lop i (Rop j w v) (u + deltaR i j w v) = Rop j (Lop i w u) (v + deltaL i j w u) := by
  have hdR : deltaR i j w v = 0 := by
    unfold deltaR; split_ifs <;> simp_all
  have hdL : deltaL i j w u = 0 := by
    unfold deltaL; split_ifs <;> simp_all
  rw [hdR, hdL, add_zero, add_zero]
  have hL := LInv_mul_simpleSwap h₁ h₂
  have hR := RInv_simpleSwap_mul h₁ h₂
  by_cases hr : RInv j w.2 ∧ v ≠ 0
  · rw [Rop_pos hr.1 hr.2]
    by_cases hl : LInv i w.2 ∧ u ≠ 0
    · rw [Lop_pos (w := rmul _ w) hl.1 hl.2, Lop_pos hl.1 hl.2,
        Rop_pos (w := lmul _ w) hr.1 hr.2]
      exact lmul_rmul _ _ _
    · rw [Lop_neg (w := rmul _ w) hl, Lop_neg hl,
        Rop_pos (w := lrefl i w) ((hR).mpr hr.1) hr.2]
      exact lrefl_rmul _ _ _
  · rw [Rop_neg hr]
    by_cases hl : LInv i w.2 ∧ u ≠ 0
    · rw [Lop_pos (w := rrefl j w) (hL.mpr hl.1) hl.2, Lop_pos hl.1 hl.2,
        Rop_neg (w := lmul _ w) hr]
      exact (rrefl_lmul _ _ _).symm
    · rw [Lop_neg (w := rrefl j w) (by rw [rrefl_snd, hL]; exact hl), Lop_neg hl,
        Rop_neg (w := lrefl i w) (by rw [lrefl_snd, hR]; exact hr)]
      exact lrefl_rrefl_generic w h₁ h₂

/-! ### The torus elements attached to a simple root pair -/

theorem sy_neg_left (a x : Fˣ) : sy c (-a) x = sy c (-1) x + sy c a x := by
  rw [← sy_mul_left, neg_one_mul]

theorem sy_neg_right (x a : Fˣ) : sy c x (-a) = sy c x (-1) + sy c x a := by
  rw [← sy_mul_right, neg_one_mul]

theorem eps_symm_apply {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : (σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) ∨
      (σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc)) (k : Fin (m + 1)) :
    eps (F := F) j (σ.symm k) = eps i k := by
  have hk : (σ.symm k = j.castSucc ∨ σ.symm k = j.succ) ↔ (k = i.castSucc ∨ k = i.succ) := by
    rw [σ.symm_apply_eq, σ.symm_apply_eq]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, or_comm]
  unfold eps
  by_cases hk' : k = i.castSucc ∨ k = i.succ
  · rw [ite_eq_left (hk.mpr hk'), ite_eq_left hk']
  · rw [ite_eq_right (fun h' => hk' (hk.mp h')), ite_eq_right hk']

theorem eps_fixed (j : Fin m) (k : Fin (m + 1)) (h₁ : k ≠ j.castSucc) (h₂ : k ≠ j.succ) :
    eps (F := F) j k = 1 := by
  simp [eps, h₁, h₂]

theorem adjacent_of_plus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    (σ j.castSucc : ℕ) = σ j.succ + 1 ∨ (σ j.succ : ℕ) = σ j.castSucc + 1 := by
  right; rw [h.1, h.2]; simp

theorem adjacent_of_minus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) :
    (σ j.castSucc : ℕ) = σ j.succ + 1 ∨ (σ j.succ : ℕ) = σ j.castSucc + 1 := by
  left; rw [h.1, h.2]; simp

theorem colSign_plus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    colSign (F := F) σ j.succ = colSign σ j.castSucc := by
  rw [colSign_succ_of_adjacent σ j (adjacent_of_plus h), h.1, h.2,
    ite_eq_right (Fin.castSucc_lt_succ (i := i)).not_gt, mul_one]

theorem colSign_minus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) :
    colSign (F := F) σ j.succ = -colSign σ j.castSucc := by
  rw [colSign_succ_of_adjacent σ j (adjacent_of_minus h), h.1, h.2,
    ite_eq_left (Fin.castSucc_lt_succ (i := i)), mul_neg_one]

theorem torusAct_htil_plus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    torusAct c σ (htil c j) = htil c i := by
  ext1
  · funext k
    exact eps_symm_apply (Or.inl h) k
  · have he : ∀ k, k ≠ j.castSucc → k ≠ j.succ → eps (F := F) j k = 1 := eps_fixed j
    rw [torusAct_a]
    simp only [htil]
    rw [gamma0_pair σ j _ he, signSum_pair σ j _ he, colSign_plus h, h.1, h.2,
      ite_eq_right (Fin.castSucc_lt_succ (i := i)).not_gt]
    simp only [eps, true_or, or_true, ite_true, add_zero]
    rw [sy_negOne_right_add_self, add_zero]

theorem torusAct_htil_minus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) :
    torusAct c σ (htil c j) = htil c i := by
  ext1
  · funext k
    exact eps_symm_apply (Or.inr h) k
  · have he : ∀ k, k ≠ j.castSucc → k ≠ j.succ → eps (F := F) j k = 1 := eps_fixed j
    rw [torusAct_a]
    simp only [htil]
    rw [gamma0_pair σ j _ he, signSum_pair σ j _ he, colSign_minus h, h.1, h.2,
      ite_eq_left (Fin.castSucc_lt_succ (i := i))]
    simp only [eps, true_or, or_true, ite_true]
    rw [sy_neg_left (colSign σ j.castSucc) (-1)]
    have t₁ := sy_negOne_add_self (c := c) (-1)
    have t₂ := sy_negOne_right_add_self (c := c) (colSign σ j.castSucc)
    linear_combination (norm := abel) t₁ + t₂

theorem torusAct_arr_minus {i j : Fin m} {σ : Perm (Fin (m + 1))}
    (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) (y : Fˣ) :
    torusAct c σ (arr j y) = ell i y := by
  ext1
  · funext k
    simp only [torusAct_d, arr, ell]
    by_cases h₁ : k = i.castSucc
    · subst h₁
      rw [σ.symm_apply_eq.mpr h.2.symm, dpair_succ, dpair_castSucc]
    · by_cases h₂ : k = i.succ
      · subst h₂
        rw [σ.symm_apply_eq.mpr h.1.symm, dpair_castSucc, dpair_succ, inv_inv]
      · have h₁' : σ.symm k ≠ j.castSucc := fun e => h₂ (by rw [← h.1, ← e, σ.apply_symm_apply])
        have h₂' : σ.symm k ≠ j.succ := fun e => h₁ (by rw [← h.2, ← e, σ.apply_symm_apply])
        rw [dpair_of_ne j y h₁' h₂', dpair_of_ne i y⁻¹ h₁ h₂]
  · have he : ∀ k, k ≠ j.castSucc → k ≠ j.succ → dpair (F := F) j y k = 1 :=
      fun k h₁ h₂ => dpair_of_ne j y h₁ h₂
    rw [torusAct_a]
    simp only [arr, ell]
    rw [gamma0_pair σ j _ he, signSum_pair σ j _ he, colSign_minus h, h.1, h.2,
      ite_eq_left (Fin.castSucc_lt_succ (i := i))]
    rw [sy_neg_left (colSign σ j.castSucc)]
    simp only [dpair_castSucc, dpair_succ, sy_inv_right]
    have t₁ := sy_self' (c := c) y
    have t₂ := sy_negOne_add_self (c := c) y
    linear_combination (norm := abel) -t₁ - t₂

theorem torusAct_mul_simpleSwap_htil (σ : Perm (Fin (m + 1))) (j : Fin m) :
    torusAct c (σ * simpleSwap j) (htil c j) = torusAct c σ (htil c j) := by
  ext1
  · funext k
    simp only [torusAct_d, htil, symm_mul_simpleSwap]
    by_cases h₁ : σ.symm k = j.castSucc
    · rw [h₁, simpleSwap_castSucc]; simp [eps]
    · by_cases h₂ : σ.symm k = j.succ
      · rw [h₂, simpleSwap_succ]; simp [eps]
      · rw [simpleSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  · have he : ∀ k, k ≠ j.castSucc → k ≠ j.succ → eps (F := F) j k = 1 := eps_fixed j
    rw [torusAct_a, torusAct_a]
    simp only [htil]
    rw [gamma0_pair _ j _ he, gamma0_pair _ j _ he,
      signSum_pair _ j _ he, signSum_pair _ j _ he, colSign_mul_simpleSwap,
      colSign_mul_simpleSwap]
    simp only [Perm.mul_apply, simpleSwap_castSucc, simpleSwap_succ, ite_true,
      ite_eq_right (castSucc_ne_succ j).symm, ite_true]
    simp only [eps, true_or, or_true, ite_true]
    have hne : σ j.castSucc ≠ σ j.succ := σ.injective.ne (castSucc_ne_succ j)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · simp only [hlt, hlt.not_gt, ite_true, ite_false, mul_one, sy_mul_left]
      have t₁ := sy_negOne_add_self (c := c) (-1)
      linear_combination (norm := abel) t₁
    · simp only [hlt, hlt.not_gt, ite_true, ite_false, mul_one, sy_mul_left]
      abel

/-! ### Identities in the torus extension -/

theorem torusAct_simpleSwap_d_castSucc (i : Fin m) (x : TorusExt c (m + 1)) :
    (torusAct c (simpleSwap i) x).d i.castSucc = x.d i.succ := by
  rw [torusAct_d, simpleSwap_symm, simpleSwap_castSucc]

theorem torusAct_simpleSwap_d_succ (i : Fin m) (x : TorusExt c (m + 1)) :
    (torusAct c (simpleSwap i) x).d i.succ = x.d i.castSucc := by
  rw [torusAct_d, simpleSwap_symm, simpleSwap_succ]

theorem torusAct_simpleSwap_d_of_ne (i : Fin m) (x : TorusExt c (m + 1)) {k : Fin (m + 1)}
    (h₁ : k ≠ i.castSucc) (h₂ : k ≠ i.succ) : (torusAct c (simpleSwap i) x).d k = x.d k := by
  rw [torusAct_d, simpleSwap_symm, simpleSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem torusAct_simpleSwap_a (i : Fin m) (x : TorusExt c (m + 1)) :
    (torusAct c (simpleSwap i) x).a =
      x.a + sy c (x.d i.castSucc) (x.d i.succ) + sy c (-1) (x.d i.succ) := by
  rw [torusAct_a, gamma0_simpleSwap, signSum_simpleSwap]

theorem sy_div_left (a b x : Fˣ) : sy c (a / b) x = sy c a x - sy c b x := by
  rw [div_eq_mul_inv, sy_mul_left, sy_inv_left, sub_eq_add_neg]

theorem sy_div_right (x a b : Fˣ) : sy c x (a / b) = sy c x a - sy c x b := by
  rw [div_eq_mul_inv, sy_mul_right, sy_inv_right, sub_eq_add_neg]

/-- Identity (b2): moving the left torus element across a left reflection in the case
`σ β = α`. -/
theorem ell_mul_eq (i : Fin m) (h : TorusExt c (m + 1)) (y : Fˣ) :
    ell i (h.d i.castSucc / h.d i.succ * y) * h = torusAct c (simpleSwap i) h * ell i y := by
  ext1
  · funext k
    simp only [TorusExt.mul_d, Pi.mul_apply, ell]
    by_cases h₁ : k = i.castSucc
    · subst h₁
      rw [dpair_castSucc, dpair_castSucc, torusAct_simpleSwap_d_castSucc]
      ext; simp; field_simp
    · by_cases h₂ : k = i.succ
      · subst h₂
        rw [dpair_succ, dpair_succ, torusAct_simpleSwap_d_succ]
        ext; simp; field_simp
      · rw [dpair_of_ne i _ h₁ h₂, dpair_of_ne i _ h₁ h₂, torusAct_simpleSwap_d_of_ne i h h₁ h₂,
          one_mul, mul_one]
  · simp only [TorusExt.mul_a, ell, beta_dpair_left, beta_dpair_right, torusAct_simpleSwap_a,
      torusAct_simpleSwap_d_succ, sy_inv_left, sy_inv_right, neg_neg, sy_mul_left, sy_mul_right,
      sy_div_left, sy_div_right]
    have e1 := sy_self' (c := c) (h.d i.castSucc)
    have e2 := sy_negOne_add_self (c := c) (h.d i.castSucc)
    have e3 := sy_negOne_add_self (c := c) (h.d i.succ)
    have e4 := sy_swap (c := c) (h.d i.castSucc) (h.d i.succ)
    have e5 := sy_swap (c := c) (h.d i.castSucc) y
    linear_combination (norm := abel) e1 + e2 - e3 - e4 + e5

@[simp] theorem ell_d (i : Fin m) (z : Fˣ) : (ell (c := c) i z).d = dpair i z⁻¹ := rfl
@[simp] theorem ell_a (i : Fin m) (z : Fˣ) : (ell (c := c) i z).a = sy c (-1) z := rfl
@[simp] theorem arr_d (j : Fin m) (z : Fˣ) : (arr (c := c) j z).d = dpair j z := rfl
@[simp] theorem arr_a (j : Fin m) (z : Fˣ) : (arr (c := c) j z).a = sy c (-1) z := rfl

theorem eps_castSucc (i : Fin m) : eps (F := F) i i.castSucc = -1 := by simp [eps]
theorem eps_succ (i : Fin m) : eps (F := F) i i.succ = -1 := by simp [eps]
theorem eps_of_ne (i : Fin m) {k : Fin (m + 1)} (h₁ : k ≠ i.castSucc) (h₂ : k ≠ i.succ) :
    eps (F := F) i k = 1 := by simp [eps, h₁, h₂]

/-- Identity (c2), for `σ β = -α`. -/
theorem ell_mul_mul_ell_eq_htil (i : Fin m) (h : TorusExt c (m + 1)) (v : Fˣ) :
    ell i (-(v⁻¹ * (h.d i.castSucc / h.d i.succ))) * (h * ell i v) =
      torusAct c (simpleSwap i) h * htil c i := by
  rw [← neg_one_mul (v⁻¹ * _)]
  ext1
  · funext k
    simp only [TorusExt.mul_d, Pi.mul_apply, ell, htil]
    by_cases h₁ : k = i.castSucc
    · subst h₁
      rw [dpair_castSucc, dpair_castSucc, torusAct_simpleSwap_d_castSucc, eps_castSucc]
      ext; simp; field_simp
    · by_cases h₂ : k = i.succ
      · subst h₂
        rw [dpair_succ, dpair_succ, torusAct_simpleSwap_d_succ, eps_succ]
        ext; simp; field_simp
      · rw [dpair_of_ne i _ h₁ h₂, dpair_of_ne i _ h₁ h₂, torusAct_simpleSwap_d_of_ne i h h₁ h₂,
          eps_of_ne i h₁ h₂, one_mul, mul_one]
  · simp only [TorusExt.mul_a, TorusExt.mul_d, Pi.mul_apply, ell, htil, beta_dpair_left,
      beta_dpair_right, torusAct_simpleSwap_a, torusAct_simpleSwap_d_succ, eps_eq_dpair,
      dpair_castSucc, sy_inv_left, sy_inv_right, neg_neg, sy_mul_left, sy_mul_right,
      sy_div_left, sy_div_right]
    have e1 := sy_self' (c := c) v
    have e2 := sy_self' (c := c) (h.d i.castSucc)
    have e3 := sy_swap (c := c) (-1) (h.d i.castSucc)
    have sA := sy_swap (c := c) v (h.d i.castSucc)
    have sB := sy_swap (c := c) (h.d i.castSucc) (h.d i.succ)
    have t1 := sy_negOne_add_self (c := c) (h.d i.castSucc)
    have t2 := sy_negOne_add_self (c := c) (h.d i.succ)
    linear_combination (norm := abel) e1 + e2 - e3 - sA - sB + t1 + t1 - t2

/-- Identity (c4), for `σ β = -α`. -/
theorem torusAct_mul_ell (i : Fin m) (h : TorusExt c (m + 1)) (v : Fˣ) :
    torusAct c (simpleSwap i) (h * ell i v) =
      ell i (v⁻¹ * (h.d i.castSucc / h.d i.succ)) * h := by
  ext1
  · funext k
    by_cases h₁ : k = i.castSucc
    · subst h₁
      simp only [torusAct_simpleSwap_d_castSucc, TorusExt.mul_d, Pi.mul_apply, ell_d,
        dpair_castSucc, dpair_succ]
      ext; simp; field_simp
    · by_cases h₂ : k = i.succ
      · subst h₂
        simp only [torusAct_simpleSwap_d_succ, TorusExt.mul_d, Pi.mul_apply, ell_d, dpair_succ,
          dpair_castSucc]
        ext; simp; field_simp
      · simp only [torusAct_simpleSwap_d_of_ne i _ h₁ h₂, TorusExt.mul_d, Pi.mul_apply, ell_d,
          dpair_of_ne i _ h₁ h₂, one_mul, mul_one]
  · simp only [TorusExt.mul_a, TorusExt.mul_d, Pi.mul_apply, ell, beta_dpair_left,
      beta_dpair_right, torusAct_simpleSwap_a, dpair_castSucc, dpair_succ, sy_inv_left,
      sy_inv_right, neg_neg, sy_mul_left, sy_mul_right, sy_div_left, sy_div_right]
    have e1 := sy_self' (c := c) v
    have e2 := sy_self' (c := c) (h.d i.castSucc)
    have sA := sy_swap (c := c) v (h.d i.castSucc)
    have sB := sy_swap (c := c) (h.d i.castSucc) (h.d i.succ)
    have sC := sy_swap (c := c) v (h.d i.succ)
    have t1 := sy_negOne_add_self (c := c) (h.d i.castSucc)
    have t2 := sy_negOne_add_self (c := c) (h.d i.succ)
    have t3 := sy_negOne_add_self (c := c) v
    linear_combination (norm := abel) -e1 - e2 + sA + sB - sC - t1 + t2 + t3

/-- Identity (c5), for `σ β = -α`: the generic case, a consequence of the Steinberg relation
`c(Q, 1 - Q) = 1`. -/
theorem ell_mul_mul_ell_steinberg (i : Fin m) (h : TorusExt c (m + 1)) (u v Q : Fˣ)
    (hQ : (Q : F) = 1 - ((h.d i.succ * u * v / h.d i.castSucc : Fˣ) : F)) :
    ell i (-1 * (Q * (h.d i.castSucc / h.d i.succ) * v⁻¹)) * (h * ell i v) =
      ell i u * h * ell i (-1 * (Q * (h.d i.castSucc / h.d i.succ) * u⁻¹)) := by
  ext1
  · funext k
    by_cases h₁ : k = i.castSucc
    · subst h₁
      simp only [TorusExt.mul_d, Pi.mul_apply, ell_d, dpair_castSucc]
      ext; simp; field_simp
    · by_cases h₂ : k = i.succ
      · subst h₂
        simp only [TorusExt.mul_d, Pi.mul_apply, ell_d, dpair_succ]
        ext; simp; field_simp
      · simp only [TorusExt.mul_d, Pi.mul_apply, ell_d, dpair_of_ne i _ h₁ h₂, one_mul, mul_one]
  · have st := sy_steinberg (c := c) Q (h.d i.succ * u * v / h.d i.castSucc)
      (by rw [hQ]; ring)
    simp only [sy_mul_right, sy_div_right] at st
    simp only [TorusExt.mul_a, TorusExt.mul_d, Pi.mul_apply, ell_a, ell_d, beta_dpair_left,
      beta_dpair_right, dpair_castSucc, dpair_succ, sy_inv_left, sy_inv_right, neg_neg,
      sy_mul_left, sy_mul_right, sy_div_left, sy_div_right, inv_inv]
    have eV := sy_self' (c := c) v
    have eI := sy_self' (c := c) (h.d i.castSucc)
    have eU := sy_self' (c := c) u
    have eH := sy_self' (c := c) (h.d i.succ)
    have sw1 := sy_swap (c := c) v (h.d i.castSucc)
    have sw2 := sy_swap (c := c) u (h.d i.succ)
    have sw3 := sy_swap (c := c) Q u
    have sw4 := sy_swap (c := c) Q (h.d i.succ)
    have sw5 := sy_swap (c := c) (-1) u
    have sw6 := sy_swap (c := c) (-1) (h.d i.succ)
    have tI := sy_negOne_add_self (c := c) (h.d i.castSucc)
    have tU := sy_negOne_add_self (c := c) u
    have tH := sy_negOne_add_self (c := c) (h.d i.succ)
    linear_combination (norm := abel)
      eV + eI + tI - sw1 - sw2 + sw5 - eU - tU + sw6 - eH - tH + sw3 + sw4 - st

/-! ### The two special positions -/

section Special

variable {i j : Fin m} {σ : Perm (Fin (m + 1))}

theorem mul_simpleSwap_eq_of_pair
    (h : (σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) ∨
      (σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc)) :
    σ * simpleSwap j = simpleSwap i * σ := by
  ext1 k
  simp only [Perm.mul_apply]
  by_cases h₁ : k = j.castSucc
  · subst h₁
    rw [simpleSwap_castSucc]
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb, simpleSwap_castSucc]
    · rw [ha, hb, simpleSwap_succ]
  · by_cases h₂ : k = j.succ
    · subst h₂
      rw [simpleSwap_succ]
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb, simpleSwap_succ]
      · rw [ha, hb, simpleSwap_castSucc]
    · have h₁' : σ k ≠ i.castSucc := by
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact fun e => h₁ (σ.injective (e.trans ha.symm))
        · exact fun e => h₂ (σ.injective (e.trans hb.symm))
      have h₂' : σ k ≠ i.succ := by
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact fun e => h₂ (σ.injective (e.trans hb.symm))
        · exact fun e => h₁ (σ.injective (e.trans ha.symm))
      have e1 : simpleSwap j k = k := Equiv.swap_apply_of_ne_of_ne h₁ h₂
      have e2 : simpleSwap i (σ k) = σ k := Equiv.swap_apply_of_ne_of_ne h₁' h₂'
      rw [e1, e2]

theorem simpleSwap_mul_mul_simpleSwap_of_pair
    (h : (σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) ∨
      (σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc)) :
    simpleSwap i * σ * simpleSwap j = σ := by
  rw [mul_assoc, mul_simpleSwap_eq_of_pair h, ← mul_assoc, simpleSwap_mul_self, one_mul]

theorem not_LInv_of_plus (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    ¬LInv i σ := by
  unfold LInv
  rw [σ.symm_apply_eq.mpr h.1.symm, σ.symm_apply_eq.mpr h.2.symm]
  exact (Fin.castSucc_lt_succ (i := j)).not_gt

theorem not_RInv_of_plus (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    ¬RInv j σ := by
  unfold RInv
  rw [h.1, h.2]
  exact (Fin.castSucc_lt_succ (i := i)).not_gt

theorem LInv_of_minus (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) : LInv i σ := by
  unfold LInv
  rw [σ.symm_apply_eq.mpr h.1.symm, σ.symm_apply_eq.mpr h.2.symm]
  exact Fin.castSucc_lt_succ

theorem RInv_of_minus (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) : RInv j σ := by
  unfold RInv
  rw [h.1, h.2]
  exact Fin.castSucc_lt_succ

theorem plus_mul_simpleSwap (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    (σ * simpleSwap j) j.castSucc = i.succ ∧ (σ * simpleSwap j) j.succ = i.castSucc := by
  simp [Perm.mul_apply, simpleSwap_castSucc, simpleSwap_succ, h.1, h.2]

theorem minus_mul_simpleSwap (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) :
    (σ * simpleSwap j) j.castSucc = i.castSucc ∧ (σ * simpleSwap j) j.succ = i.succ := by
  simp [Perm.mul_apply, simpleSwap_castSucc, simpleSwap_succ, h.1, h.2]

theorem plus_simpleSwap_mul (h : σ j.castSucc = i.castSucc ∧ σ j.succ = i.succ) :
    (simpleSwap i * σ) j.castSucc = i.succ ∧ (simpleSwap i * σ) j.succ = i.castSucc := by
  simp [Perm.mul_apply, simpleSwap_castSucc, simpleSwap_succ, h.1, h.2]

theorem minus_simpleSwap_mul (h : σ j.castSucc = i.succ ∧ σ j.succ = i.castSucc) :
    (simpleSwap i * σ) j.castSucc = i.castSucc ∧ (simpleSwap i * σ) j.succ = i.succ := by
  simp [Perm.mul_apply, simpleSwap_castSucc, simpleSwap_succ, h.1, h.2]

theorem colScal_ratio_plus (w : WSet c m)
    (h : w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ) :
    colScal w j.castSucc / colScal w j.succ = w.1.d i.castSucc / w.1.d i.succ := by
  simp only [colScal, colSign_plus h, h.1, h.2]
  rw [mul_div_mul_right_eq_div]

theorem colScal_ratio_minus (w : WSet c m)
    (h : w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc) :
    colScal w j.succ / colScal w j.castSucc = -(w.1.d i.castSucc / w.1.d i.succ) := by
  simp only [colScal, colSign_minus h, h.1, h.2]
  ext; simp; field_simp

end Special

/-! ### The special cases of the commutation -/

theorem Lop_Rop_plus {i j : Fin m} (w : WSet c m) (u v : F)
    (hp : w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ) :
    Lop i (Rop j w v) (u + deltaR i j w v) = Rop j (Lop i w u) (v + deltaL i j w u) := by
  set f : Fˣ := w.1.d i.castSucc / w.1.d i.succ with hf
  have hR : deltaR i j w v = v * f := by
    unfold deltaR
    rw [ite_eq_right (not_RInv_of_plus hp), ite_eq_left hp, colScal_ratio_plus w hp]
  have hL : deltaL i j w u = u * (f : F)⁻¹ := by
    unfold deltaL
    rw [ite_eq_right (not_LInv_of_plus hp), ite_eq_left hp, ← inv_div, colScal_ratio_plus w hp,
      Units.val_inv_eq_inv_val]
  have hLs : LInv i (w.2 * simpleSwap j) := LInv_of_minus (plus_mul_simpleSwap hp)
  have hRs : RInv j (simpleSwap i * w.2) := RInv_of_minus (plus_simpleSwap_mul hp)
  have hσ := mul_simpleSwap_eq_of_pair (Or.inl hp)
  have hfz : (f : F) ≠ 0 := f.ne_zero
  have hrel : u + v * f = f * (v + u * (f : F)⁻¹) := by field_simp; ring
  rw [hR, hL, Rop_neg (fun h => not_RInv_of_plus hp h.1),
    Lop_neg (fun h => not_LInv_of_plus hp h.1)]
  by_cases hz : v + u * (f : F)⁻¹ = 0
  · have hz' : u + v * f = 0 := by rw [hrel, hz, mul_zero]
    rw [hz', hz, Lop_neg (fun h => h.2 rfl), Rop_neg (fun h => h.2 rfl)]
    simp only [lrefl, rrefl]
    simp only [not_RInv_of_plus hp, hLs, not_LInv_of_plus hp, hRs, ite_true, ite_false,
      mul_one]
    rw [simpleSwap_mul_mul_simpleSwap_of_pair (Or.inl hp), torusAct_htil_plus hp, ← mul_assoc,
      simpleSwap_mul_mul_simpleSwap_of_pair (Or.inl hp)]
  · have hz' : u + v * f ≠ 0 := by rw [hrel]; exact mul_ne_zero hfz hz
    rw [Lop_pos hLs hz', Rop_pos hRs hz]
    simp only [lmul, rmul, rrefl, lrefl]
    simp only [not_RInv_of_plus hp, not_LInv_of_plus hp, ite_false, mul_one]
    rw [torusAct_arr_minus (plus_simpleSwap_mul hp), hσ]
    have hu : Units.mk0 (u + v * f) hz' = f * Units.mk0 (v + u * (f : F)⁻¹) hz := by
      ext; simp only [Units.val_mk0, Units.val_mul]; exact hrel
    rw [hu, ell_mul_eq]

theorem Lop_Rop_minus {i j : Fin m} (w : WSet c m) (u v : F)
    (hm : w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc) :
    Lop i (Rop j w v) (u + deltaR i j w v) = Rop j (Lop i w u) (v + deltaL i j w u) := by
  set g : Fˣ := -(w.1.d i.castSucc / w.1.d i.succ) with hg
  have hR : deltaR i j w v = if v = 0 then 0 else v⁻¹ * g := by
    unfold deltaR
    rw [ite_eq_left (RInv_of_minus hm), colScal_ratio_minus w hm]
    by_cases hv : v = 0
    · simp [hv]
    · simp [hv, hm, hg, mul_neg]
  have hL : deltaL i j w u = if u = 0 then 0 else u⁻¹ * g := by
    unfold deltaL
    rw [ite_eq_left (LInv_of_minus hm), colScal_ratio_minus w hm]
    by_cases hu : u = 0
    · simp [hu]
    · simp [hu, hm, hg, mul_neg]
  have hLσ := LInv_of_minus hm
  have hRσ := RInv_of_minus hm
  have hLs : ¬LInv i (w.2 * simpleSwap j) := not_LInv_of_plus (minus_mul_simpleSwap hm)
  have hRs : ¬RInv j (simpleSwap i * w.2) := not_RInv_of_plus (minus_simpleSwap_mul hm)
  have hθh : torusAct c (w.2 * simpleSwap j) (htil c j) = htil c i := by
    rw [torusAct_mul_simpleSwap_htil, torusAct_htil_minus hm]
  have hσ' := simpleSwap_mul_mul_simpleSwap_of_pair (Or.inr hm)
  have hσ := mul_simpleSwap_eq_of_pair (Or.inr hm)
  have hgz : (g : F) ≠ 0 := g.ne_zero
  have hI := (w.1.d i.castSucc).ne_zero
  have hI' := (w.1.d i.succ).ne_zero
  by_cases hv : v = 0
  · by_cases hu : u = 0
    · -- both parameters vanish
      rw [hR, hL, ite_eq_left hv, ite_eq_left hu, hu, hv, add_zero, Rop_neg (fun h => h.2 rfl),
        Lop_neg (fun h => h.2 rfl), Lop_neg (fun h => h.2 rfl), Rop_neg (fun h => h.2 rfl)]
      simp only [lrefl, rrefl]
      simp only [hRσ, hLs, hLσ, hRs, ite_true, ite_false, mul_one]
      rw [hθh, map_mul, torusAct_simpleSwap_htil, mul_assoc]
    · -- only the left parameter is nonzero
      rw [hR, hL, ite_eq_left hv, ite_eq_right hu, hv, add_zero, zero_add, Rop_neg (fun h => h.2 rfl),
        Lop_neg (fun h => hLs h.1), Lop_pos hLσ hu]
      have hz : u⁻¹ * (g : F) ≠ 0 := mul_ne_zero (inv_ne_zero hu) hgz
      rw [Rop_pos (w := lmul _ w) hRσ hz]
      simp only [lrefl, rrefl, lmul, rmul]
      simp only [hRσ, hLs, ite_true, ite_false, mul_one]
      rw [hθh, ← mul_assoc, hσ', map_mul, torusAct_simpleSwap_htil, torusAct_arr_minus hm]
      have e := ell_mul_mul_ell_eq_htil (c := c) i w.1 (Units.mk0 (u⁻¹ * g) hz)
      have hu' : -((Units.mk0 (u⁻¹ * (g : F)) hz)⁻¹ * (w.1.d i.castSucc / w.1.d i.succ)) =
          Units.mk0 u hu := by
        ext; simp [hg]; field_simp
      rw [hu'] at e
      rw [← e, mul_assoc]
  · by_cases hu : u = 0
    · -- only the right parameter is nonzero
      rw [hR, hL, ite_eq_right hv, ite_eq_left hu, hu, zero_add, add_zero, Rop_pos hRσ hv,
        Lop_neg (fun h => h.2 rfl)]
      have hz : v⁻¹ * (g : F) ≠ 0 := mul_ne_zero (inv_ne_zero hv) hgz
      rw [Lop_pos (w := rmul _ w) hLσ hz, Rop_neg (fun h => hRs h.1)]
      simp only [lrefl, rrefl, lmul, rmul]
      simp only [hLσ, hRs, ite_true, ite_false, mul_one]
      rw [hσ', torusAct_arr_minus hm]
      have e := ell_mul_mul_ell_eq_htil (c := c) i w.1 (Units.mk0 v hv)
      have hv' : -((Units.mk0 v hv)⁻¹ * (w.1.d i.castSucc / w.1.d i.succ)) =
          Units.mk0 (v⁻¹ * (g : F)) hz := by
        ext; simp [hg]
      rw [hv'] at e
      rw [e]
    · -- both parameters are nonzero
      rw [hR, hL, ite_eq_right hv, ite_eq_right hu, Rop_pos hRσ hv, Lop_pos hLσ hu]
      have hrel : (u + v⁻¹ * g) * v = (v + u⁻¹ * g) * u := by field_simp
      by_cases hz : v + u⁻¹ * (g : F) = 0
      · have hz' : u + v⁻¹ * (g : F) = 0 := by
          have := hrel
          rw [hz, zero_mul] at this
          exact (mul_eq_zero.mp this).resolve_right hv
        rw [hz', hz, Lop_neg (fun h => h.2 rfl), Rop_neg (fun h => h.2 rfl)]
        simp only [lrefl, rrefl, lmul, rmul]
        simp only [hLσ, hRσ, ite_true]
        rw [hθh, torusAct_arr_minus hm, torusAct_mul_ell, hσ]
        have hu' : (Units.mk0 v hv)⁻¹ * (w.1.d i.castSucc / w.1.d i.succ) = Units.mk0 u hu := by
          ext
          have : u = -(v⁻¹ * (g : F)) := eq_neg_of_add_eq_zero_left hz'
          simp [this, hg]
        rw [hu']
      · have hz' : u + v⁻¹ * (g : F) ≠ 0 := by
          intro h
          rw [h, zero_mul] at hrel
          exact hz ((mul_eq_zero.mp hrel.symm).resolve_right hu)
        rw [Lop_pos (w := rmul _ w) hLσ hz', Rop_pos (w := lmul _ w) hRσ hz]
        simp only [lmul, rmul]
        rw [torusAct_arr_minus hm, torusAct_arr_minus hm]
        have hQ0 : (1 : F) - ((w.1.d i.succ * Units.mk0 u hu * Units.mk0 v hv /
            w.1.d i.castSucc : Fˣ) : F) ≠ 0 := by
          intro h
          apply hz'
          simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0] at h
          rw [hg]
          field_simp at h ⊢
          simp only [Units.val_neg, Units.val_div_eq_div_val]
          field_simp
          linear_combination -h
        have e := ell_mul_mul_ell_steinberg (c := c) i w.1 (Units.mk0 u hu) (Units.mk0 v hv)
          (Units.mk0 _ hQ0) (by rw [Units.val_mk0])
        have h1 : -1 * (Units.mk0 _ hQ0 * (w.1.d i.castSucc / w.1.d i.succ) *
            (Units.mk0 v hv)⁻¹) = Units.mk0 (u + v⁻¹ * (g : F)) hz' := by
          ext; simp [hg]; field_simp; ring
        have h2 : -1 * (Units.mk0 _ hQ0 * (w.1.d i.castSucc / w.1.d i.succ) *
            (Units.mk0 u hu)⁻¹) = Units.mk0 (v + u⁻¹ * (g : F)) hz := by
          ext; simp [hg]; field_simp; ring
        rw [h1, h2] at e
        rw [e]

/-- **The core commutation** (the computation of Milnor's Lemma 12.10, for the representative
`N_i = m_α(-1)` on both sides): the left action of the simple reflection `i` and the right action
of the simple reflection `j` commute on Matsumoto's set, the superdiagonal entries being
corrected by `deltaR` and `deltaL`. -/
theorem Lop_Rop {i j : Fin m} (w : WSet c m) (u v : F) :
    Lop i (Rop j w v) (u + deltaR i j w v) = Rop j (Lop i w u) (v + deltaL i j w u) := by
  by_cases hp : w.2 j.castSucc = i.castSucc ∧ w.2 j.succ = i.succ
  · exact Lop_Rop_plus w u v hp
  · by_cases hm : w.2 j.castSucc = i.succ ∧ w.2 j.succ = i.castSucc
    · exact Lop_Rop_minus w u v hm
    · exact Lop_Rop_generic w u v hp hm

/-! ### Squares of the reflections -/

theorem ell_neg_inv_mul_ell (i : Fin m) (z : Fˣ) : ell (c := c) i (-z⁻¹) * ell i z = htil c i := by
  ext1
  · funext k
    simp only [TorusExt.mul_d, Pi.mul_apply, ell_d, htil, eps_eq_dpair]
    by_cases h₁ : k = i.castSucc
    · subst h₁; simp
    · by_cases h₂ : k = i.succ
      · subst h₂; simp
      · simp [dpair_of_ne i _ h₁ h₂]
  · simp only [TorusExt.mul_a, ell_a, ell_d, htil, beta_dpair_left, dpair_castSucc]
    have key : sy c (-z⁻¹) z⁻¹ = 0 := by
      have := sy_neg_self (c := c) (-z⁻¹)
      rwa [neg_neg] at this
    rw [sy_inv_left, key, sy_neg_right (-1) z⁻¹, sy_inv_right]
    abel

theorem arr_mul_arr_neg_inv (j : Fin m) (z : Fˣ) :
    arr (c := c) j z * arr j (-z⁻¹) = htil c j := by
  ext1
  · funext k
    simp only [TorusExt.mul_d, Pi.mul_apply, arr_d, htil, eps_eq_dpair]
    by_cases h₁ : k = j.castSucc
    · subst h₁; simp
    · by_cases h₂ : k = j.succ
      · subst h₂; simp
      · simp [dpair_of_ne j _ h₁ h₂]
  · simp only [TorusExt.mul_a, arr_a, arr_d, htil, beta_dpair_left, dpair_castSucc]
    have key : sy c z (-z⁻¹) = 0 := by
      rw [show -z⁻¹ = (-z)⁻¹ by simp, sy_inv_right, sy_neg_self, neg_zero]
    rw [key, sy_neg_right (-1) z⁻¹, sy_inv_right]
    abel

theorem LInv_simpleSwap_mul_iff (i : Fin m) (σ : Perm (Fin (m + 1))) :
    LInv i (simpleSwap i * σ) ↔ ¬LInv i σ := by
  unfold LInv
  rw [simpleSwap_mul_symm_castSucc, simpleSwap_mul_symm_succ, not_lt]
  have hne : σ.symm i.castSucc ≠ σ.symm i.succ := σ.symm.injective.ne (castSucc_ne_succ i)
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

theorem RInv_mul_simpleSwap_iff (j : Fin m) (σ : Perm (Fin (m + 1))) :
    RInv j (σ * simpleSwap j) ↔ ¬RInv j σ := by
  unfold RInv
  rw [Perm.mul_apply, Perm.mul_apply, simpleSwap_castSucc, simpleSwap_succ, not_lt]
  have hne : σ j.castSucc ≠ σ j.succ := σ.injective.ne (castSucc_ne_succ j)
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

theorem torusAct_simpleSwap_simpleSwap (i : Fin m) (x : TorusExt c (m + 1)) :
    torusAct c (simpleSwap i) (torusAct c (simpleSwap i) x) = htil c i * x * (htil c i)⁻¹ := by
  have hL : LInv i (simpleSwap i) := by
    unfold LInv
    rw [simpleSwap_symm, simpleSwap_succ, simpleSwap_castSucc]
    exact Fin.castSucc_lt_succ
  rw [torusAct_simpleSwap_comp', ite_eq_left hL, simpleSwap_mul_self, torusAct_one]

/-- The square of the left action of a simple reflection is left multiplication by `h̃_i`. -/
theorem Lop_Lop (i : Fin m) (w : WSet c m) (u : F) :
    Lop i (Lop i w u) (rhoL i w u) = lmul (htil c i) w := by
  by_cases hl : LInv i w.2
  · by_cases hu : u = 0
    · have hr : rhoL i w u = 0 := by simp [rhoL, hu]
      rw [hr, Lop_neg (fun h => h.2 hu), Lop_neg (fun h => h.2 rfl)]
      have hl' : ¬LInv i (simpleSwap i * w.2) := fun h => (LInv_simpleSwap_mul_iff i w.2).mp h hl
      simp only [lrefl, lmul]
      simp only [hl, hl', ite_true, ite_false, mul_one, map_mul, torusAct_simpleSwap_simpleSwap,
        torusAct_simpleSwap_htil, ← mul_assoc, simpleSwap_mul_self, one_mul, inv_mul_cancel_right]
    · have hr : rhoL i w u = -u⁻¹ := by simp [rhoL, hl, hu]
      have hr0 : -u⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hu)
      rw [hr, Lop_pos hl hu, Lop_pos (w := lmul _ w) hl hr0, lmul_lmul]
      have : Units.mk0 (-u⁻¹) hr0 = -(Units.mk0 u hu)⁻¹ := by ext; simp
      rw [this, ell_neg_inv_mul_ell]
  · have hr : rhoL i w u = 0 := by simp [rhoL, hl]
    rw [hr, Lop_neg (fun h => hl h.1), Lop_neg (fun h => h.2 rfl)]
    have hl' : LInv i (simpleSwap i * w.2) := (LInv_simpleSwap_mul_iff i w.2).mpr hl
    simp only [lrefl, lmul]
    simp only [hl, hl', ite_true, ite_false, mul_one, torusAct_simpleSwap_simpleSwap,
      ← mul_assoc, simpleSwap_mul_self, one_mul, inv_mul_cancel_right]

/-- The square of the right action of a simple reflection is right multiplication by `h̃_j`. -/
theorem Rop_Rop (j : Fin m) (w : WSet c m) (v : F) :
    Rop j (Rop j w v) (rhoR j w v) = rmul (htil c j) w := by
  by_cases hr : RInv j w.2
  · by_cases hv : v = 0
    · have hρ : rhoR j w v = 0 := by simp [rhoR, hv]
      rw [hρ, Rop_neg (fun h => h.2 hv), Rop_neg (fun h => h.2 rfl)]
      have hr' : ¬RInv j (w.2 * simpleSwap j) := fun h => (RInv_mul_simpleSwap_iff j w.2).mp h hr
      simp only [rrefl, rmul]
      simp only [hr, hr', ite_true, ite_false, mul_one, mul_assoc, simpleSwap_mul_self,
        torusAct_mul_simpleSwap_htil]
    · have hρ : rhoR j w v = -v⁻¹ := by simp [rhoR, hr, hv]
      have hρ0 : -v⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hv)
      rw [hρ, Rop_pos hr hv, Rop_pos (w := rmul _ w) hr hρ0, rmul_rmul]
      have : Units.mk0 (-v⁻¹) hρ0 = -(Units.mk0 v hv)⁻¹ := by ext; simp
      rw [this, arr_mul_arr_neg_inv]
  · have hρ : rhoR j w v = 0 := by simp [rhoR, hr]
    rw [hρ, Rop_neg (fun h => hr h.1), Rop_neg (fun h => h.2 rfl)]
    have hr' : RInv j (w.2 * simpleSwap j) := (RInv_mul_simpleSwap_iff j w.2).mpr hr
    simp only [rrefl, rmul]
    simp only [hr, hr', ite_true, ite_false, mul_assoc, simpleSwap_mul_self, mul_one]

end Langlands.KazhdanPatterson.Matsumoto
