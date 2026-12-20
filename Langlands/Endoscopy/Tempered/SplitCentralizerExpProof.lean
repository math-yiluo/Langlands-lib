import Langlands.Endoscopy.Tempered.SplitCentralizerExpStatement
import Langlands.Endoscopy.Tempered.SplitCentralizerProof

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
universe u
namespace Principal
open IsNilpotent
variable {F : Type u} [Field F] {d k l : ℕ}

/-- Matrices supported at least `k` steps below the diagonal. -/
private def band (F : Type u) [Field F] (d k : ℕ) : Submodule F (Matrix (Fin d) (Fin d) F) where
  carrier := {A | ∀ i j, i.val < j.val + k → A i j = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {A B} ha hb := by
    intro i j hij
    rw [Matrix.add_apply, ha i j hij, hb i j hij, add_zero]
  smul_mem' a A ha := by
    intro i j hij
    rw [Matrix.smul_apply, ha i j hij, smul_zero]

variable {A B Y : Matrix (Fin d) (Fin d) F}

private theorem weaken (ha : A ∈ band F d k) (h : l ≤ k) : A ∈ band F d l := by
  intro i j hij
  exact ha i j (by omega)

private theorem vanish (ha : A ∈ band F d k) (h : d ≤ k) : A = 0 := by
  ext i j
  exact ha i j (by omega)

private theorem prod_mem (ha : A ∈ band F d k) (hb : B ∈ band F d l) :
    A * B ∈ band F d (k+l) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hir : i.val < r.val + k
  · rw [ha i r hir, zero_mul]
  · rw [hb r j (by omega), mul_zero]

private theorem pow_mem (ha : A ∈ band F d k) (r : ℕ) : A ^ r ∈ band F d (r*k) := by
  induction r with
  | zero =>
    rw [pow_zero, zero_mul]
    intro i j hij
    exact Matrix.one_apply_ne (by intro e; subst j; omega)
  | succ r ih => rw [_root_.pow_succ, Nat.succ_mul]; exact prod_mem ih ha

private theorem lower (hY : Shift Y) (ha : A * Y = Y * A) : A ∈ band F d 0 := by
  obtain ⟨a,rfl⟩ := commute_poly hY A ha
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  intro r s hrs
  exact of_not_not fun hn => by have := (power hY i.val r s).mp hn; omega

theorem commute (hY : Shift Y) (ha : A * Y = Y * A) (hb : B * Y = Y * B) :
    Commute A B := by
  obtain ⟨a,rfl⟩ := commute_poly hY A ha
  exact Commute.sum_left _ _ _ fun i _ => ((show Commute B Y from hb).symm.pow_left _).smul_left _

private theorem diag_prod (ha : A ∈ band F d 0) (hb : B ∈ band F d 0) (i : Fin d) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hj|hj
    · rw [hb j i (by omega), mul_zero]
    · rw [ha i j (by omega), zero_mul]
  · simp

variable [CharZero F]

private theorem exp_tail (ha : A ∈ band F d k) (hk : 1 ≤ k) :
    exp A - 1 - A ∈ band F d (k+1) := by
  have hn : A ^ (2+d) = 0 := vanish (pow_mem (weaken ha hk) _) (by simp)
  rw [exp_eq_sum hn, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, pow_zero, pow_one, one_smul, add_assoc, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hm : A ^ (2+r) ∈ band F d (k+1) := weaken (pow_mem ha _) (by rw [add_mul]; omega)
  intro i j hij
  rw [Matrix.smul_apply, hm i j hij, smul_zero]

private theorem exp_strict (ha : A ∈ band F d 1) : exp A - 1 ∈ band F d 1 := by
  have h := (band F d 1).add_mem (weaken (exp_tail ha le_rfl) (by decide)) ha
  rwa [sub_add_cancel] at h

private theorem exp_inj (ha : A ∈ band F d 1) (he : exp A = 1) : A = 0 := by
  have h (r : ℕ) : A ∈ band F d (r+1) := by
    induction r with
    | zero => exact ha
    | succ r ih =>
      have hh := exp_tail ih (by omega)
      rw [he, sub_self, zero_sub, Submodule.neg_mem_iff] at hh
      exact hh
  exact vanish (h d) (by omega)

private theorem exp_diag (ha : A ∈ band F d 1) (i : Fin d) : exp A i i = 1 := by
  have h := exp_strict ha i i (by omega)
  rwa [Matrix.sub_apply, Matrix.one_apply_eq, sub_eq_zero] at h

omit [CharZero F] in
private theorem pownil (ha : A ∈ band F d 1) : A ^ d = 0 :=
  vanish (pow_mem ha d) (by simp)

variable {b : Family} {n : ℕ} {Z : Mat b n F}

omit [CharZero F] in
private theorem point_ext {g h : pointCentralizer Z} (he : g.val.val.val = h.val.val.val) :
    g = h := Subtype.ext (Subtype.ext (Units.ext he))

private theorem exp_point (X : lieCentralizer Z) (hx : X.val ∈ band F (size b n) 1) :
    ∃ g : pointCentralizer Z, g.val.val.val = exp X.val := by
  have hn := pownil hx
  let g := (isUnit_exp (show IsNilpotent X.val from ⟨_,hn⟩)).unit
  have ht : (exp X.val).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have h := exp_strict hx i j (Nat.lt_succ_of_le hij.le)
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero] at h
  obtain ⟨hs,hc⟩ := X.property
  have hg : g ∈ points b n F := by
    unfold points
    refine ⟨Pinned.exp_preserves _ hs hn, ?_⟩
    split
    · apply Units.ext
      change (exp X.val).det = 1
      rw [Matrix.det_of_isLowerTriangular _ ht]
      simp [exp_diag hx]
    · exact Subgroup.mem_top _
  refine ⟨⟨⟨g,hg⟩,?_⟩,rfl⟩
  change Commute (exp X.val) Z
  rw [exp_eq_sum hn]
  exact Commute.sum_left _ _ _ fun i _ => ((show Commute X.val Z from hc).pow_left _).smul_left _

private theorem hom_exists (hY : Shift Z)
    (hl : ∀ X : lieCentralizer Z, X.val ∈ band F (size b n) 1) :
    ∃ E : Multiplicative (lieCentralizer Z) →* pointCentralizer Z,
      ∀ X, (E X).val.val.val = exp X.toAdd.val := by
  choose f hf using fun X : lieCentralizer Z => exp_point X (hl X)
  refine ⟨{ toFun := fun X => f X.toAdd
            map_one' := ?_
            map_mul' := ?_ }, fun X => hf X.toAdd⟩
  · apply point_ext
    change (f 0).val.val.val = 1
    rw [hf]
    exact exp_zero
  · intro X Y
    apply point_ext
    change (f (X.toAdd + Y.toAdd)).val.val.val = (f X.toAdd).val.val.val * (f Y.toAdd).val.val.val
    rw [hf,hf,hf]
    exact exp_add_of_commute (commute hY X.toAdd.property.2 Y.toAdd.property.2)
      ⟨_,pownil (hl X.toAdd)⟩ ⟨_,pownil (hl Y.toAdd)⟩

omit [CharZero F] in
private theorem difference (g : pointCentralizer Z) :
    g.val.val.val - (g⁻¹).val.val.val ∈ lieCentralizer Z := by
  let J := gram b n F
  have hadj (a : pointCentralizer Z) : a.val.val.valᵀ * J = J * (a⁻¹).val.val.val := by
    have h : a.val.val.valᵀ * J * a.val.val.val = J := a.val.property.1
    change _ = J * (a.val.val⁻¹).val
    calc
      _ = a.val.val.valᵀ * J * a.val.val.val * (a.val.val⁻¹).val := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by rw [h]
  have hi := hadj g⁻¹
  rw [inv_inv] at hi
  constructor
  · change _ * J + J * _ = 0
    rw [Matrix.transpose_sub, sub_mul, mul_sub, hadj, hi, sub_add_sub_cancel, sub_self]
  · rw [sub_mul, mul_sub, show g.val.val.val * Z = Z * g.val.val.val from g.property,
      show (g⁻¹).val.val.val * Z = Z * (g⁻¹).val.val.val from (g⁻¹).property]

omit [CharZero F] in
private theorem signs (hY : Shift Z)
    (hl : ∀ X : lieCentralizer Z, X.val ∈ band F (size b n) 1)
    (g : pointCentralizer Z) (i : Index b n) : g.val.val.val i i = 1 ∨ g.val.val.val i i = -1 := by
  have hd : (g.val.val.val - (g⁻¹).val.val.val) i i = 0 := hl ⟨_,difference g⟩ i i (by omega)
  rw [Matrix.sub_apply, sub_eq_zero] at hd
  have h := diag_prod (lower hY (A := g.val.val.val) g.property)
    (lower hY (A := (g⁻¹).val.val.val) (g⁻¹).property) i
  rw [show g.val.val.val * (g⁻¹).val.val.val = 1 from g.val.val.mul_inv,
    Matrix.one_apply_eq, ← hd] at h
  rw [← sq_eq_one_iff, sq]
  exact h.symm

private theorem correction (hY : Shift Z) {g : pointCentralizer Z} (hk : 1 ≤ k)
    (hg : g.val.val.val - 1 ∈ band F (size b n) k) :
    ∃ X : lieCentralizer Z, g.val.val.val - exp X.val ∈ band F (size b n) (k+1) := by
  let a := g.val.val.val
  let b' := (g⁻¹).val.val.val
  let X : lieCentralizer Z := (2 : F)⁻¹ • (⟨a - b', difference g⟩ : lieCentralizer Z)
  have hb : b' ∈ band F (size b n) 0 := lower hY (g⁻¹).property
  have hab : a * b' = 1 := g.val.val.mul_inv
  have ht : (a - 1) - X.val = (2 : F)⁻¹ • ((a - 1) * (a - 1) * b') := by
    change _ - (2 : F)⁻¹ • (a - b') = _
    apply (smul_right_injective (Mat b n F) (two_ne_zero : (2 : F) ≠ 0))
    dsimp only
    rw [smul_sub, smul_inv_smul₀ (two_ne_zero : (2 : F) ≠ 0),
      smul_inv_smul₀ (two_ne_zero : (2 : F) ≠ 0), two_smul,
      mul_assoc, sub_mul a 1 b', hab, one_mul, mul_sub, mul_one, sub_mul, hab, one_mul]
    abel
  have hdiff : (a - 1) - X.val ∈ band F (size b n) (k+1) := by
    rw [ht]
    exact Submodule.smul_mem _ _ (weaken (prod_mem (prod_mem hg hg) hb) (by omega))
  have hx : X.val ∈ band F (size b n) k := by
    have h := (band F (size b n) k).sub_mem hg (weaken hdiff (Nat.le_succ k))
    change (a - 1) - ((a - 1) - X.val) ∈ _ at h
    rwa [sub_sub_cancel] at h
  refine ⟨X, ?_⟩
  change a - exp X.val ∈ _
  convert (band F (size b n) (k+1)).sub_mem hdiff (exp_tail hx hk) using 1
  abel

private theorem covers (hY : Shift Z)
    (E : Multiplicative (lieCentralizer Z) →* pointCentralizer Z)
    (he : ∀ X, (E X).val.val.val = exp X.toAdd.val) (r : ℕ)
    (hk : 1 ≤ k) (hr : size b n ≤ k + r) (g : pointCentralizer Z)
    (hg : g.val.val.val - 1 ∈ band F (size b n) k) : g ∈ E.range := by
  induction r generalizing k g with
  | zero =>
    have h : g = 1 := point_ext (sub_eq_zero.mp (vanish hg (by omega)))
    rw [h]
    exact E.range.one_mem
  | succ r ih =>
    obtain ⟨X,hx⟩ := correction hY hk hg
    let e := E (Multiplicative.ofAdd X)
    have hm : e ∈ E.range := ⟨_,rfl⟩
    have hl : (e⁻¹).val.val.val ∈ band F (size b n) 0 := lower hY (e⁻¹).property
    have hstep : (e⁻¹ * g).val.val.val - 1 ∈ band F (size b n) (k+1) := by
      rw [show exp X.val = e.val.val.val from (he _).symm] at hx
      have hp := prod_mem hl hx
      rw [zero_add, mul_sub, show (e⁻¹).val.val.val * e.val.val.val = 1 from e.val.val.inv_mul] at hp
      exact hp
    exact (E.range.mul_mem_cancel_left (E.range.inv_mem hm)).mp
      (ih (k := k+1) (by omega) (by omega) _ hstep)

private theorem injective_exp (hl : ∀ X : lieCentralizer Z, X.val ∈ band F (size b n) 1)
    (E : Multiplicative (lieCentralizer Z) →* pointCentralizer Z)
    (he : ∀ X, (E X).val.val.val = exp X.toAdd.val) : Function.Injective E := by
  intro X Y h
  have hm : E (X * Y⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  have hz : (X * Y⁻¹).toAdd = 0 := by
    apply Subtype.ext
    apply exp_inj (hl _)
    rw [← he, hm]
    rfl
  exact mul_inv_eq_one.mp (congrArg Multiplicative.ofAdd hz)

end Principal
open Principal

theorem splitCentralizerExp : SplitCentralizerExpStatement.{u} := by
  intro F _ _ b n c hc
  let Z := ∑ i : Fin n, c i • negativeSimple b F i
  have hY : Shift Z := opposite_shift c hc
  have hl : ∀ X : lieCentralizer Z, X.val ∈ band F (size b n) 1 := by
    have le : lieCentralizer Z ≤ band F (size b n) 1 := by
      have hspan : Submodule.span F (Set.range (fun i : Fin n => Z ^ (2 * i.val + 1))) =
          lieCentralizer Z := (splitCentralizer F b n c hc).2.2.2.1
      rw [← hspan]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩ r s hrs
      exact of_not_not fun hn => by have := (power hY (2*i.val+1) r s).mp hn; omega
    exact fun X => le X.property
  obtain ⟨E,he⟩ := hom_exists hY hl
  refine ⟨fun X => pownil (hl X), signs hY hl, E, he, injective_exp hl E he, ?_⟩
  intro g
  constructor
  · rintro ⟨X,rfl⟩ i
    rw [he]
    exact exp_diag (hl _) _
  · intro hd
    apply covers hY E he (size b n) (k := 1) le_rfl (by omega)
    intro i j hij
    rw [Matrix.sub_apply]
    by_cases h : i = j
    · subst j
      rw [hd, Matrix.one_apply_eq, sub_self]
    · rw [Matrix.one_apply_ne h, sub_zero]
      exact lower hY (A := g.val.val.val) g.property i j (by omega)

end Langlands.Endoscopy.SplitBC
