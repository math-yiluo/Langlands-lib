import Langlands.BaseChange.RotationCosetTables

/-! # Repeated rotation tables and scaling by the twist order -/

noncomputable section

namespace Langlands.BaseChange.CyclicRotationTableScaling

open GeneralLinear Geometric MinimalRepresentativeTables RotationCosetTables RepeatedBlockShape

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

private theorem le_shifted_index_iff {q q' a b n : ℕ} (ha : a < n) (hb : b < n) :
    a + n * q ≤ b + n * q' ↔ q < q' ∨ (q = q' ∧ a ≤ b) := by
  rcases lt_trichotomy q q' with h | rfl | h
  · have hstep := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hstep
    have hl : a + n * q ≤ b + n * q' := by omega
    simp [h, hl]
  · simp
  · have hstep := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hstep
    have hl : ¬ a + n * q ≤ b + n * q' := by omega
    simp [h.ne', Nat.not_lt_of_ge h.le, hl]

private theorem stepIndex_periodic {s t e : ℕ} (v : Fin t → ℕ) (hv : ∑ i, v i = s) :
    let v' (i : Fin (e * t)) := v ⟨i % t, Nat.mod_lt _ (length_pos_of_lt i.isLt)⟩
    let hv' : ∑ i, v' i = e * s := (sum_mod_eq v).trans (congrArg (e * ·) hv)
    ∀ q : Fin e, ∀ a : Fin s,
      stepIndex v' hv' (finProdFinEquiv (q, a)) = finProdFinEquiv (q, stepIndex v hv a) := by
  intro v' hv'
  let es : Fin e × Fin s ≃ Fin (e * s) := finProdFinEquiv
  let et : Fin e × Fin t ≃ Fin (e * t) := finProdFinEquiv
  let κ (a : Fin (e * s)) := et ((es.symm a).1, stepIndex v hv (es.symm a).2)
  have hm : Monotone κ := by
    intro a b hab
    obtain ⟨⟨q, a⟩, rfl⟩ := es.surjective a
    obtain ⟨⟨q', b⟩, rfl⟩ := es.surjective b
    simp only [es, Fin.le_def, finProdFinEquiv_apply_val] at hab
    simp only [κ, Equiv.symm_apply_apply, et, Fin.le_def, finProdFinEquiv_apply_val]
    rcases (le_shifted_index_iff a.isLt b.isLt).mp hab with h | ⟨h, hab⟩
    · exact (le_shifted_index_iff (stepIndex v hv a).isLt (stepIndex v hv b).isLt).mpr (Or.inl h)
    · exact (le_shifted_index_iff (stepIndex v hv a).isLt (stepIndex v hv b).isLt).mpr
        (Or.inr ⟨h, stepIndex_monotone v hv hab⟩)
  have hcard (i : Fin (e * t)) : (Finset.univ.filter fun a => κ a = i).card = v' i := by
    obtain ⟨⟨q, i⟩, rfl⟩ := et.surjective i
    let ι : Fin s ↪ Fin (e * s) := ⟨fun a => es (q, a), fun a b h =>
      congrArg Prod.snd (es.injective h)⟩
    have heq : Finset.univ.filter (fun a => κ a = et (q, i)) =
        (Finset.univ.filter fun a => stepIndex v hv a = i).map ι := by
      ext a
      obtain ⟨⟨q', a⟩, rfl⟩ := es.surjective a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, κ, Equiv.symm_apply_apply,
        EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Finset.mem_map, ι]
      constructor
      · rintro ⟨rfl, hi⟩
        exact ⟨a, hi, rfl⟩
      · rintro ⟨b, hb, h⟩
        have h' := es.injective h
        have hba : b = a := congrArg Prod.snd h'
        exact ⟨(congrArg Prod.fst h').symm, hba ▸ hb⟩
    rw [heq, Finset.card_map, card_stepIndex_eq]
    change v i = v ⟨(i.val + t * q.val) % t, _⟩
    congr 1
    apply Fin.ext
    change i.val = (i.val + t * q.val) % t
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hk := eq_stepIndex hm hv' hcard
  intro q a
  rw [← hk]
  exact congrArg et (by rw [show finProdFinEquiv (q, a) = es (q, a) from rfl, Equiv.symm_apply_apply])

/-- Deleting the zero parts of a repeated column repeats the shape obtained
by deleting the zero parts of the single column. -/
theorem periodicShape_eq_repeat {s k : ℕ} (α : BlockShape s) (β : BlockShape k)
    (a : Tables α β) (e : ℕ) (j : Fin β.length) :
    periodicShape α β a e j =
      repeatShape (genShape (fun i => a.1 i j) (a.2.2 j)) e (e * β.size j) rfl := by
  let v (i : Fin α.length) := a.1 i j
  let X := genShape v (a.2.2 j)
  let f : Fin e × Fin (β.size j) ≃ Fin (e * β.size j) := finProdFinEquiv
  have hseg (q : Fin e) (b : Fin (β.size j)) :
      stepIndex (periodicColumn α β a e j) (sum_periodicColumn α β a e j) (f (q, b)) =
        finProdFinEquiv (q, stepIndex v (a.2.2 j) b) := stepIndex_periodic v (a.2.2 j) q b
  have hrep (q : Fin e) (b : Fin (β.size j)) :
      blockIndex (repeatShape X e (e * β.size j) rfl) (f (q, b)) =
        finProdFinEquiv (q, blockIndex X b) := by
    apply Fin.ext
    have hp := β.positive j
    have hd : (b.val + β.size j * q.val) / β.size j = q.val := by
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt b.isLt, zero_add]
    have hm : (⟨(b.val + β.size j * q.val) % β.size j, Nat.mod_lt _ hp⟩ : Fin (β.size j)) = b :=
      by
        apply Fin.ext
        change (b.val + β.size j * q.val) % β.size j = b.val
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [blockIndex_repeatShape _ _ _ _ hp]
    simp only [f, finProdFinEquiv_apply_val, hd, hm]
    rw [Nat.mul_comm q.val X.length, Nat.add_comm]
  apply eq_of_blockIndex_eq_iff
  intro b c
  obtain ⟨⟨q, b⟩, rfl⟩ := f.surjective b
  obtain ⟨⟨q', c⟩, rfl⟩ := f.surjective c
  rw [periodicShape, blockIndex_genShape_eq_iff, hseg, hseg, hrep, hrep]
  have hpair : finProdFinEquiv (q, blockIndex X b) = finProdFinEquiv (q', blockIndex X c) ↔
      q = q' ∧ blockIndex X b = blockIndex X c := by
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  have hstep : finProdFinEquiv (q, stepIndex v (a.2.2 j) b) =
      finProdFinEquiv (q', stepIndex v (a.2.2 j) c) ↔
      q = q' ∧ stepIndex v (a.2.2 j) b = stepIndex v (a.2.2 j) c := by
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  exact hstep.trans ((and_congr_right (fun _ =>
    (blockIndex_genShape_eq_iff v (a.2.2 j) b c).symm)).trans hpair.symm)

/-- If the positive parts of a composition all have size `r`, every part is
zero or `r`, and conversely. -/
theorem genShape_size_eq_iff {t n : ℕ} (v : Fin t → ℕ) (hv : ∑ i, v i = n) (r : ℕ) :
    (∀ i, (genShape v hv).size i = r) ↔ ∀ i, v i = 0 ∨ v i = r := by
  let B := genShape v hv
  have hcount (a : Fin n) : B.size (blockIndex B a) = v (stepIndex v hv a) := by
    rw [← card_blockIndex_eq B, ← card_stepIndex_eq v hv]
    congr 1
    ext x
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      blockIndex_genShape_eq_iff v hv x a
  constructor
  · intro h i
    by_cases hi : v i = 0
    · exact Or.inl hi
    · have hcard := card_stepIndex_eq v hv i
      have hp : 0 < (Finset.univ.filter fun a : Fin n => stepIndex v hv a = i).card := by
        rw [hcard]
        exact Nat.pos_of_ne_zero hi
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact Or.inr (ha ▸ (hcount a).symm.trans (h (blockIndex B a)))
  · intro h i
    have hcard := card_blockIndex_eq B i
    have hp : 0 < (Finset.univ.filter fun a : Fin n => blockIndex B a = i).card := by
      rw [hcard]
      exact B.positive i
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [← ha, hcount]
    exact (h _).resolve_left (fun h0 => (B.positive _).ne' ((hcount a).trans h0))

/-- Scaling a table entry by the character order identifies binary tables
with the tables in the scaled margins whose entries are zero or `r`. -/
def scaledBinaryTablesEquiv {s k : ℕ} (α : BlockShape s) (β : BlockShape k) {r : ℕ} (hr : 0 < r) :
    {a : Tables α β // ∀ i j, a.1 i j ≤ 1} ≃
      {a : Tables (scaleShape α r (r * s) rfl hr) (scaleShape β r (r * k) rfl hr) //
        ∀ i j, a.1 i j = 0 ∨ a.1 i j = r} where
  toFun a := ⟨⟨fun i j => r * a.1.1 i j, ⟨fun i => by rw [← Finset.mul_sum, a.1.2.1],
      fun j => by rw [← Finset.mul_sum, a.1.2.2]⟩⟩, fun i j => by
    change r * a.1.1 i j = 0 ∨ r * a.1.1 i j = r
    have h := a.2 i j
    rcases (show a.1.1 i j = 0 ∨ a.1.1 i j = 1 by omega) with h | h <;> simp [h]⟩
  invFun a :=
    have hdiv (i : Fin α.length) (j : Fin β.length) : r * (a.1.1 i j / r) = a.1.1 i j :=
      by
        apply Nat.mul_div_cancel'
        rcases a.2 i j with h | h <;> simp [h]
    ⟨⟨fun i j => a.1.1 i j / r, ⟨fun i => by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hdiv i j), a.1.2.1], fun j => by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => hdiv i j), a.1.2.2]⟩⟩, fun i j => by
      change a.1.1 i j / r ≤ 1
      rcases a.2 i j with h | h <;> simp [h, Nat.div_self hr]⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    exact Nat.mul_div_cancel_left _ hr
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    change r * (a.1.1 i j / r) = a.1.1 i j
    rcases a.2 i j with h | h <;> simp [h, Nat.div_self hr]

open Classical in
/-- The surviving scaled tables have the binary table count of the unscaled margins. -/
theorem card_scaledBinaryTables {s k : ℕ} (α : BlockShape s) (β : BlockShape k)
    {r : ℕ} (hr : 0 < r) :
    (Finset.univ.filter fun a : Tables (scaleShape α r (r * s) rfl hr)
      (scaleShape β r (r * k) rfl hr) => ∀ i j, a.1 i j = 0 ∨ a.1 i j = r).card =
      (Finset.univ.filter fun a : Tables α β => ∀ i j, a.1 i j ≤ 1).card := by
  simpa only [Fintype.card_subtype] using (Fintype.card_congr (scaledBinaryTablesEquiv α β hr)).symm

end Langlands.BaseChange.CyclicRotationTableScaling

namespace Langlands.BaseChange

open GeneralLinear MinimalRepresentativeTables RotationCosetTables CyclicRotationTableScaling

open Classical in
/-- Repeated columns give repeated shapes, and scaling identifies the two
finite table counts used in Waldspurger V.11. -/
def CyclicRotationTableScalingStatement : Prop :=
  ∀ {s k r : ℕ} (α : BlockShape s) (β : BlockShape k) (hr : 0 < r),
    ((Finset.univ.filter fun a : Tables (scaleShape α r (r * s) rfl hr)
      (scaleShape β r (r * k) rfl hr) => ∀ i j, a.1 i j = 0 ∨ a.1 i j = r).card =
      (Finset.univ.filter fun a : Tables α β => ∀ i j, a.1 i j ≤ 1).card) ∧
    ∀ (a : Tables α β) (e : ℕ) (j : Fin β.length), periodicShape α β a e j =
      repeatShape (genShape (fun i => a.1 i j) (a.2.2 j)) e (e * β.size j) rfl

theorem cyclicRotationTableScaling : CyclicRotationTableScalingStatement := by
  intro s k r α β hr
  exact ⟨card_scaledBinaryTables α β hr, periodicShape_eq_repeat α β⟩

end Langlands.BaseChange
