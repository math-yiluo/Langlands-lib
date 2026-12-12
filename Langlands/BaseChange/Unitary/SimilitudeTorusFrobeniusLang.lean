import Langlands.BaseChange.Unitary.LangGeneralLinear
import Langlands.BaseChange.Unitary.FrobeniusCompletionTwist
import Langlands.BaseChange.Unitary.SimilitudeSplitNorm

/-! # Lang surjectivity for the antidiagonal similitude torus -/

noncomputable section

set_option autoImplicit false

open Langlands.GroupTheory (LangSurjective)
open ValuativeRel Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section Reversal

variable {I U : Type*} [CommGroup U]

/-- In the split coordinates of the diagonal torus, interchanging the
quadratic embeddings replaces an entry by the multiplier divided by the
entry at the opposite index. -/
def similitudeTorusReversal (r : I → I) (hr : Function.Involutive r) :
    MulAut ((I → U) × U) where
  toFun x := (fun i => x.2 * (x.1 (r i))⁻¹, x.2)
  invFun x := (fun i => x.2 * (x.1 (r i))⁻¹, x.2)
  left_inv x := Prod.ext (funext fun i => by simp [hr i, mul_inv_rev]) rfl
  right_inv x := Prod.ext (funext fun i => by simp [hr i, mul_inv_rev]) rfl
  map_mul' x y := Prod.ext (funext fun i => by
    change (x.2 * y.2) * (x.1 (r i) * y.1 (r i))⁻¹ =
      (x.2 * (x.1 (r i))⁻¹) * (y.2 * (y.1 (r i))⁻¹)
    rw [mul_inv_rev]
    ac_rfl) rfl

/-- Apply a coefficient automorphism to each diagonal entry and the multiplier. -/
def similitudeTorusCoefficients (φ : MulAut U) : MulAut ((I → U) × U) :=
  MulEquiv.prodCongr (MulEquiv.piCongrRight fun _ : I => φ) φ

theorem similitudeTorusCoefficients_pow (φ : MulAut U) (m : ℕ) :
    (similitudeTorusCoefficients (I := I) φ) ^ m =
      similitudeTorusCoefficients (φ ^ m) := by
  have hmul (a b : MulAut U) : similitudeTorusCoefficients (I := I) (a * b) =
      similitudeTorusCoefficients a * similitudeTorusCoefficients b := rfl
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ, ih, pow_succ, hmul]

theorem similitudeTorusCoefficients_commute_reversal
    (r : I → I) (hr : Function.Involutive r) (φ : MulAut U) :
    Commute (similitudeTorusCoefficients (I := I) φ) (similitudeTorusReversal r hr) := by
  apply MulEquiv.ext
  intro x
  refine Prod.ext (funext fun i => ?_) rfl
  change φ (x.2 * (x.1 (r i))⁻¹) = φ x.2 * (φ (x.1 (r i)))⁻¹
  rw [map_mul, map_inv]

theorem similitudeTorusReversal_sq (r : I → I) (hr : Function.Involutive r) :
    (similitudeTorusReversal (U := U) r hr) ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  rw [pow_two]
  exact (similitudeTorusReversal r hr).left_inv x

theorem langSurjective_similitudeTorusCoefficients (φ : MulAut U) (hφ : LangSurjective φ) :
    LangSurjective (similitudeTorusCoefficients (I := I) φ) := by
  intro a
  obtain ⟨b, hb⟩ := hφ a.2
  choose x hx using fun i => hφ (a.1 i)
  exact ⟨(x, b), Prod.ext (funext hx) hb⟩

/-- Solve the multiplier equation first. On a two-step orbit of the reversal,
substitution gives the Lang equation for the square of the coefficient
automorphism. At a fixed index the equation uses inverted Frobenius. -/
theorem langSurjective_similitudeTorusReversal_mul [LinearOrder I]
    (r : I → I) (hr : Function.Involutive r) (φ : MulAut U)
    (hφ : LangSurjective φ) (hφ₂ : LangSurjective (φ ^ 2 : MulAut U))
    (hInv : LangSurjective (fun x => (φ x)⁻¹)) :
    LangSurjective (similitudeTorusReversal r hr * similitudeTorusCoefficients (I := I) φ :
      MulAut ((I → U) × U)) := by
  classical
  intro a
  obtain ⟨b, hb⟩ := hφ a.2
  let c (i : I) := φ b * (a.1 i)⁻¹
  choose fixed hfixed using fun i => hInv (c i)⁻¹
  choose first hfirst using fun i => hφ₂ (φ (c (r i)) * (c i)⁻¹)
  have hfixed' (i : I) : fixed i * φ (fixed i) = c i := by
    calc
      fixed i * φ (fixed i) = ((fixed i)⁻¹ * (φ (fixed i))⁻¹)⁻¹ := by
        rw [mul_inv_rev, inv_inv, inv_inv, mul_comm]
      _ = c i := by rw [hfixed i, inv_inv]
  have hfirst' (i : I) :
      (first i)⁻¹ * φ (φ (first i)) = φ (c (r i)) * (c i)⁻¹ := by
    simpa only [pow_two, MulAut.mul_apply] using hfirst i
  let x (i : I) := if i = r i then fixed i else
    if i < r i then first i else c i * (φ (first (r i)))⁻¹
  have hx (i : I) : x i * φ (x (r i)) = c i := by
    by_cases hi : i = r i
    · rw [← hi]
      simpa only [x, ite_eq_left hi] using hfixed' i
    have hne : r i ≠ r (r i) := by simpa only [hr i] using Ne.symm hi
    by_cases hlt : i < r i
    · have hnot : ¬ r i < r (r i) := by simpa only [hr i] using not_lt_of_ge hlt.le
      simp only [x, ite_eq_right hi, ite_eq_left hlt, ite_eq_right hne, ite_eq_right hnot]
      rw [hr i, map_mul, map_inv]
      calc
        first i * (φ (c (r i)) * (φ (φ (first i)))⁻¹) =
            φ (c (r i)) * ((first i)⁻¹ * φ (φ (first i)))⁻¹ := by
          rw [mul_inv_rev, inv_inv]
          ac_rfl
        _ = c i := by
          rw [hfirst' i, mul_inv_rev, inv_inv, mul_comm (φ (c (r i))) (c i * _),
            inv_mul_cancel_right]
    · have hlt' : r i < r (r i) := by
        rw [hr i]
        exact lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hi)
      simp only [x, ite_eq_right hi, ite_eq_right hlt, ite_eq_right hne, ite_eq_left hlt',
        inv_mul_cancel_right]
  refine ⟨(x, b), Prod.ext (funext fun i => ?_) hb⟩
  change (x i)⁻¹ * (φ b * (φ (x (r i)))⁻¹) = a.1 i
  calc
    (x i)⁻¹ * (φ b * (φ (x (r i)))⁻¹) =
        φ b * (x i * φ (x (r i)))⁻¹ := by
      rw [mul_inv_rev]
      ac_rfl
    _ = a.1 i := by
      rw [hx i]
      dsimp only [c]
      rw [mul_inv_rev, inv_inv, mul_comm (φ b), inv_mul_cancel_right]

end Reversal

section CompletedIntegers

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Arithmetic Frobenius on the units of the completed unramified integers. -/
def integerUnitFrobenius : MulAut (Integers F)ˣ :=
  Units.mapEquiv (arithmeticFrobenius F).toRingEquiv.toMulEquiv

theorem integerUnitFrobenius_pow (m : ℕ) (u : (Integers F)ˣ) :
    (integerUnitFrobenius F ^ m) u =
      Units.map (((arithmeticFrobenius F).toRingEquiv ^ m).toRingHom.toMonoidHom) u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    apply Units.ext
    simp only [pow_succ', MulAut.mul_apply, ih]
    rfl

/-- The two rank-one matrix Lang maps give the unit and inverse-unit maps. -/
theorem langSurjective_integerUnitFrobenius (m : ℕ) (hm : 0 < m) :
    LangSurjective (integerUnitFrobenius F ^ m : MulAut (Integers F)ˣ) ∧
    LangSurjective (fun u => ((integerUnitFrobenius F ^ m) u)⁻¹) := by
  let e := (scalarGeneralLinear (Integers F)).symm
  obtain ⟨hl, hi⟩ := langSurjective_arithmeticFrobenius_matrix F 1 m hm
  constructor
  · refine langSurjective_of_intertwining e.toMonoidHom e.surjective (fun x => ?_) hl
    rw [integerUnitFrobenius_pow]
    rfl
  · refine langSurjective_of_intertwining e.toMonoidHom e.surjective (fun x => ?_) hi
    rw [integerUnitFrobenius_pow]
    rfl

set_option maxHeartbeats 700000 in
/-- Every positive power of split or reversed Frobenius has a surjective
Lang map on the integral diagonal similitude coordinates. -/
theorem langSurjective_similitudeTorusFrobenius {I : Type*} [LinearOrder I]
    (r : I → I) (hr : Function.Involutive r) (m : ℕ) (hm : 0 < m) :
    LangSurjective (similitudeTorusCoefficients (I := I) (integerUnitFrobenius F) ^ m :
      MulAut ((I → (Integers F)ˣ) × (Integers F)ˣ)) ∧
    LangSurjective ((similitudeTorusReversal r hr *
      similitudeTorusCoefficients (integerUnitFrobenius F)) ^ m :
      MulAut ((I → (Integers F)ˣ) × (Integers F)ˣ)) := by
  let R := similitudeTorusReversal (U := (Integers F)ˣ) r hr
  let φ := integerUnitFrobenius F
  have hR : R ^ 2 = 1 := similitudeTorusReversal_sq r hr
  have hp : R ^ m = R ^ (m % 2) := by
    conv_lhs => rw [← Nat.mod_add_div m 2]
    rw [pow_add, pow_mul, hR, one_pow, mul_one]
  obtain ⟨hφ, hInv⟩ := langSurjective_integerUnitFrobenius F m hm
  have hsplit := langSurjective_similitudeTorusCoefficients (I := I) (φ ^ m) hφ
  constructor
  · rw [similitudeTorusCoefficients_pow]
    exact hsplit
  · change LangSurjective ((R * similitudeTorusCoefficients φ) ^ m :
      MulAut ((I → (Integers F)ˣ) × (Integers F)ˣ))
    rw [(similitudeTorusCoefficients_commute_reversal r hr φ).symm.mul_pow,
      similitudeTorusCoefficients_pow, hp]
    have hparity : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hparity with h | h
    · simpa only [h, pow_zero, one_mul] using hsplit
    · have hR' : R ^ (m % 2) = R := (congrArg (fun k : ℕ => R ^ k) h).trans (pow_one R)
      have hφ₂ : LangSurjective ((φ ^ m) ^ 2 : MulAut (Integers F)ˣ) := by
        rw [← pow_mul]
        exact (langSurjective_integerUnitFrobenius F (m * 2) (by omega)).1
      exact hR'.symm ▸ langSurjective_similitudeTorusReversal_mul r hr (φ ^ m) hφ hφ₂ hInv

end CompletedIntegers

end Langlands.BaseChange.Unitary
