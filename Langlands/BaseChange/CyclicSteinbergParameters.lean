import Langlands.BaseChange.CyclicSteinbergWeylSupport
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Parameters in Waldspurger V.5 and V.6

The inducing parameters have a root of unity for the row and a geometric
progression for the position in the row. These give the regularity of the
parameters, the vanishing factor for an adjacent collision, and the
invariance of the parahoric coefficient under the cyclic row shift.
-/

open scoped BigOperators

namespace Langlands.BaseChange

open CyclicSteinbergWeylSupport

namespace CyclicSteinbergParameters

variable {r m : ℕ}

private noncomputable def gridValue (q scale : ℝ) (ζ : ℂ) (h : Fin r) (k : ℕ) : ℂ :=
  ζ ^ h.val * ((scale : ℂ) * (q : ℂ) ^ k)

private theorem gridValue_succ (q scale : ℝ) (ζ : ℂ) (h : Fin r) (k : ℕ) :
    gridValue q scale ζ h (k + 1) = (q : ℂ) * gridValue q scale ζ h k := by
  simp only [gridValue, pow_succ]
  ac_rfl

private theorem gridValue_eq_iff {q scale : ℝ} {ζ : ℂ} (hq : 1 < q) (hs : 0 < scale)
    (hζ : IsPrimitiveRoot ζ r) (h h' : Fin r) (k k' : ℕ) :
    gridValue q scale ζ h k = gridValue q scale ζ h' k' ↔ h = h' ∧ k = k' := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hn := Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (Nat.ne_zero_of_lt h.isLt)
  have hnorm (j : Fin r) (l : ℕ) : ‖gridValue q scale ζ j l‖ = scale * q ^ l := by
    simp only [gridValue, norm_mul, norm_pow, hn, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hq₀.le]
  constructor
  · intro heq
    have habs := congrArg norm heq
    rw [hnorm, hnorm] at habs
    have hk := (pow_right_strictMono₀ hq).injective (mul_left_cancel₀ hs.ne' habs)
    subst k'
    have hne : (scale : ℂ) * (q : ℂ) ^ k ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hs.ne') (pow_ne_zero _ (by exact_mod_cast hq₀.ne'))
    exact ⟨Fin.ext (hζ.pow_inj h.isLt h'.isLt (mul_right_cancel₀ hne heq)), rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The value at the uniformizer of the inducing character in V.5.
At position `k` in row `h` this is `ζ ^ h * scale * q ^ k`, with indices
starting at zero. -/
noncomputable def parameter (q scale : ℝ) (ζ : ℂ) (i : Fin (r * m)) : ℂ :=
  gridValue q scale ζ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2.val

@[simp]
private theorem parameter_apply (q scale : ℝ) (ζ : ℂ) (h : Fin r) (k : Fin m) :
    parameter q scale ζ (finProdFinEquiv (h, k)) = gridValue q scale ζ h k.val := by
  rw [parameter, Equiv.symm_apply_apply]

/-- Distinct coordinates give distinct inducing parameters. -/
theorem parameter_injective {q scale : ℝ} {ζ : ℂ} (hq : 1 < q) (hs : 0 < scale)
    (hζ : IsPrimitiveRoot ζ r) : Function.Injective (parameter (r := r) (m := m) q scale ζ) := by
  intro i j hij
  obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨h', k'⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [parameter_apply] at hij
  obtain ⟨rfl, hk⟩ := (gridValue_eq_iff hq hs hζ h h' k.val k'.val).mp hij
  rw [Fin.ext hk]

/-- A parameter is `q` times another precisely one position later in the same row. -/
theorem parameter_eq_q_mul_iff {q scale : ℝ} {ζ : ℂ} (hq : 1 < q) (hs : 0 < scale)
    (hζ : IsPrimitiveRoot ζ r) (i j : Fin (r * m)) :
    parameter q scale ζ i = (q : ℂ) * parameter q scale ζ j ↔
      (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 ∧
      (finProdFinEquiv.symm i).2.val = (finProdFinEquiv.symm j).2.val + 1 := by
  unfold parameter
  rw [← gridValue_succ, gridValue_eq_iff hq hs hζ]

/-- The first regularity condition in V.4 for the parameters in V.5. -/
theorem parameter_ne_q_mul_of_lt {q scale : ℝ} {ζ : ℂ} (hq : 1 < q) (hs : 0 < scale)
    (hζ : IsPrimitiveRoot ζ r) {i j : Fin (r * m)} (hij : i < j) :
    parameter q scale ζ i ≠ (q : ℂ) * parameter q scale ζ j := by
  obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨h', k'⟩, rfl⟩ := finProdFinEquiv.surjective j
  intro heq
  obtain ⟨hh, hk⟩ := (parameter_eq_q_mul_iff hq hs hζ _ _).mp heq
  simp only [Equiv.symm_apply_apply] at hh hk
  subst h'
  change k.val + m * h.val < k'.val + m * h.val at hij
  omega

/-- The permutation `a` in V.5 sends each row to the preceding row cyclically. -/
def rowRotation (r m : ℕ) : Equiv.Perm (Fin (r * m)) :=
  (permuteRows m (finRotate r))⁻¹

/-- The inverse row shift scales every inducing parameter by `ζ`. -/
theorem parameter_rowRotation_inv (q scale : ℝ) {ζ : ℂ} (hζ : ζ ^ r = 1)
    (i : Fin (r * m)) :
    parameter q scale ζ ((rowRotation r m)⁻¹ i) = ζ * parameter q scale ζ i := by
  obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [rowRotation, inv_inv, permuteRows_apply, parameter_apply]
  have hpow : ζ ^ (finRotate r h).val = ζ * ζ ^ h.val := by
    cases r with
    | zero => exact h.elim0
    | succ r =>
      by_cases hh : h = Fin.last r
      · subst h
        rw [finRotate_last, Fin.val_zero, pow_zero, ← pow_succ', Fin.val_last, hζ]
      · rw [coe_finRotate_of_ne_last hh, pow_succ']
  simp only [gridValue, hpow, mul_assoc]

/-- Ordered pairs in a common column block in the product of V.3. -/
def columnPairs (r m : ℕ) : Finset (Fin (r * m) × Fin (r * m)) :=
  Finset.univ.filter fun ij => ij.1 < ij.2 ∧
    ((columnEquiv r m).symm ij.1).1 = ((columnEquiv r m).symm ij.2).1

/-- Evaluate the parahoric coefficient of V.3 at a tuple of parameters. -/
noncomputable def parahoricCoefficient (normalization : ℂ) (q : ℝ) (x : Fin (r * m) → ℂ) : ℂ :=
  normalization * ∏ ij ∈ columnPairs r m, (x ij.1 - (q : ℂ) * x ij.2) / (x ij.1 - x ij.2)

/-- Each factor in the parahoric coefficient is unchanged by a common nonzero scale. -/
theorem parahoricCoefficient_mul (normalization : ℂ) (q : ℝ) (x : Fin (r * m) → ℂ)
    {d : ℂ} (hd : d ≠ 0) :
    parahoricCoefficient normalization q (fun i => d * x i) =
      parahoricCoefficient normalization q x := by
  unfold parahoricCoefficient
  congr 1
  apply Finset.prod_congr rfl
  intro ij _
  have hcomm : (q : ℂ) * (d * x ij.2) = d * ((q : ℂ) * x ij.2) := by ac_rfl
  rw [hcomm, ← mul_sub, ← mul_sub, mul_div_mul_left _ _ hd]

/-- Equality of the first specialized coefficient used in the reindexing at V.6. -/
theorem parahoricCoefficient_rowRotation (normalization : ℂ) (q scale : ℝ)
    {ζ : ℂ} (hr : r ≠ 0) (hζ : ζ ^ r = 1) (p : Equiv.Perm (Fin (r * m))) :
    parahoricCoefficient normalization q (fun i =>
      parameter q scale ζ ((p * rowRotation r m)⁻¹ i)) =
      parahoricCoefficient normalization q (fun i => parameter q scale ζ (p⁻¹ i)) := by
  have hne : ζ ≠ 0 := by
    intro heq
    rw [heq, zero_pow hr] at hζ
    exact zero_ne_one hζ
  simpa only [mul_inv_rev, Equiv.Perm.mul_apply, parameter_rowRotation_inv q scale hζ] using
    parahoricCoefficient_mul normalization q (fun i => parameter q scale ζ (p⁻¹ i)) hne

/-- A repeated image column forces a zero factor in the coefficient in V.6. -/
theorem parahoricCoefficient_eq_zero_of_collision {b : ℕ}
    (normalization : ℂ) (q scale : ℝ) (ζ : ℂ)
    (w : Equiv.Perm (Fin (r * (b + 1)))) (a : Equiv.Perm (Fin r)) (h : Fin r)
    (hw : StrictMono fun k : Fin (b + 1) => w (finProdFinEquiv (h, k)))
    (hrepeat : ¬Function.Injective (imageColumn w h)) :
    parahoricCoefficient normalization q (fun i => parameter q scale ζ
      ((w * reverseRows r (b + 1) * permuteRows (b + 1) a)⁻¹ i)) = 0 := by
  obtain ⟨k, hk⟩ := exists_adjacent_imageColumn_eq w h hw hrepeat
  let i := w (finProdFinEquiv (h, k.castSucc))
  let j := w (finProdFinEquiv (h, k.succ))
  have hij : (i, j) ∈ columnPairs r (b + 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw k.castSucc_lt_succ, hk⟩
  have hpre (l : Fin (b + 1)) :
      (w * reverseRows r (b + 1) * permuteRows (b + 1) a)⁻¹ (w (finProdFinEquiv (h, l))) =
        finProdFinEquiv (a.symm h, l.rev) := by
    apply Equiv.Perm.inv_eq_iff_eq.mpr
    simp only [Equiv.Perm.mul_apply, permuteRows_apply, Equiv.apply_symm_apply, reverseRows_apply,
      Fin.rev_rev]
  have hrev : k.castSucc.rev.val = k.succ.rev.val + 1 := by
    change (b + 1) - (k.val + 1) = (b + 1) - (k.val + 1 + 1) + 1
    have := k.isLt
    omega
  unfold parahoricCoefficient
  rw [Finset.prod_eq_zero hij ?_, mul_zero]
  change (parameter q scale ζ ((w * reverseRows r (b + 1) * permuteRows (b + 1) a)⁻¹ i) -
    (q : ℂ) * parameter q scale ζ ((w * reverseRows r (b + 1) * permuteRows (b + 1) a)⁻¹ j)) / _ = 0
  rw [show i = _ from rfl, show j = _ from rfl, hpre, hpre, parameter_apply, parameter_apply,
    hrev, gridValue_succ, sub_self, zero_div]

end CyclicSteinbergParameters

open CyclicSteinbergParameters

/-- Regularity, row rotation, and the specialized parahoric coefficient in V.5–V.6. -/
def CyclicSteinbergParametersStatement : Prop :=
  (∀ (r m : ℕ) (q scale : ℝ) (ζ : ℂ), 1 < q → 0 < scale → IsPrimitiveRoot ζ r →
    Function.Injective (parameter (r := r) (m := m) q scale ζ) ∧
      ∀ i j : Fin (r * m), i < j → parameter q scale ζ i ≠ (q : ℂ) * parameter q scale ζ j) ∧
  (∀ (r m : ℕ) (q scale : ℝ) (ζ : ℂ), ζ ^ r = 1 → ∀ i : Fin (r * m),
    parameter q scale ζ ((rowRotation r m)⁻¹ i) = ζ * parameter q scale ζ i) ∧
  (∀ (r m : ℕ) (q scale : ℝ) (ζ normalization : ℂ), r ≠ 0 → ζ ^ r = 1 →
    ∀ p : Equiv.Perm (Fin (r * m)),
      parahoricCoefficient normalization q (fun i =>
        parameter q scale ζ ((p * rowRotation r m)⁻¹ i)) =
        parahoricCoefficient normalization q (fun i => parameter q scale ζ (p⁻¹ i))) ∧
  (∀ (r b : ℕ) (q scale : ℝ) (ζ normalization : ℂ)
      (w : Equiv.Perm (Fin (r * (b + 1)))) (a : Equiv.Perm (Fin r)) (h : Fin r),
    (StrictMono fun k : Fin (b + 1) => w (finProdFinEquiv (h, k))) →
    (¬Function.Injective (imageColumn w h)) →
    parahoricCoefficient normalization q (fun i => parameter q scale ζ
      ((w * reverseRows r (b + 1) * permuteRows (b + 1) a)⁻¹ i)) = 0)

theorem cyclicSteinbergParameters : CyclicSteinbergParametersStatement :=
  ⟨fun _ _ _ _ _ hq hs hζ => ⟨parameter_injective hq hs hζ,
      fun _ _ => parameter_ne_q_mul_of_lt hq hs hζ⟩,
    fun _ _ q scale _ => parameter_rowRotation_inv q scale,
    fun _ _ q scale _ normalization => parahoricCoefficient_rowRotation normalization q scale,
    fun _ _ q scale ζ normalization => parahoricCoefficient_eq_zero_of_collision
      normalization q scale ζ⟩

end Langlands.BaseChange
