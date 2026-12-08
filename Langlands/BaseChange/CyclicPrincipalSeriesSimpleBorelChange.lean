import Langlands.BaseChange.CyclicPrincipalSeriesIntertwiningTail

/-!
# Upper Borel change of variables in a simple intertwining integral

An upper triangular matrix acts on the simple root coordinate by an affine
change. The inducing character of the resulting triangular factor accounts
for the diagonal permutation, and the half modulus accounts for the
Jacobian of the change of variables.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.Induction
open Langlands.Conductor.UnramifiedPrincipalSeries

universe u

namespace Langlands.BaseChange.CyclicPrincipalSeriesSimpleBorelChange

open CyclicPrincipalSeriesIntertwiningTail

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {ϖ : Fˣ}
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)

local notation "G" => GeneralLinear (m + 1) F
local notation "B" => upperTriangularSubgroup (m + 1) F
local notation "P" => GeneralLinear.permutation (m + 1) F

/-- The multiplier of the simple root coordinate under the upper Borel. -/
def rootScale (i j : Fin (m + 1)) (b : B) : Fˣ :=
  diagonalUnit m j b / diagonalUnit m i b

/-- The translation of the simple root coordinate under the upper Borel. -/
def rootShift (i j : Fin (m + 1)) (b : B) : F :=
  b.val i j / (diagonalUnit m i b : F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The upper triangular factor after the affine change of root coordinate has
the adjacent transposition of the original diagonal. -/
theorem exists_mul_simpleRootPoint {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (b : B) (t : F) :
    ∃ c : B, (∀ r, diagonalUnit m r c = diagonalUnit m (Equiv.swap i j r) b) ∧
      simpleRootPoint (by omega : i ≠ j) t * b.val =
        c.val * simpleRootPoint (by omega : i ≠ j) ((rootScale i j b : F) * t + rootShift i j b) := by
  have hlt : i < j := by omega
  let s := Equiv.swap i j
  let n (t : F) : B := ⟨transvectionUnit i j hlt.ne t,
    UpperTriangularMaximalSolvable.transvection_mem_upper hlt t⟩
  let t' := (rootScale i j b : F) * t + rootShift i j b
  let u := n t * b * (n t')⁻¹
  have hzero : (b.val : Matrix _ _ F) j i = 0 := b.property hlt
  have hu : u.val i j = 0 := by
    change (Matrix.transvection i j t * b.val.val * Matrix.transvection i j (-t')) i j = 0
    rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_same, hzero]
    change b.val i j + t * (diagonalUnit m j b : F) +
      (-t') * ((diagonalUnit m i b : F) + t * 0) = 0
    simp only [t', rootScale, rootShift, Units.val_div_eq_div_val, mul_zero, add_zero]
    rw [div_mul_eq_mul_div, mul_comm (↑(diagonalUnit m j b) : F) t, ← add_div, add_comm _ (b.val i j),
      neg_mul, div_mul_cancel₀ _ (diagonalUnit m i b).ne_zero, add_neg_cancel]
  have hs : (P s)⁻¹ = P s := by rw [← map_inv, Equiv.swap_inv]
  have hupper : (P s)⁻¹ * u.val * P s ∈ B := by
    have h := (CyclicIwahoriSimpleCosets.permutation_swap_conj_mem_upper_iff hij u.property).mpr hu
    simpa only [s, hs] using h
  let c : B := ⟨(P s)⁻¹ * u.val * P s, hupper⟩
  have hn (x : F) (r : Fin (m + 1)) : diagonalUnit m r (n x) = 1 := by
    apply Units.ext
    by_cases h : r = i
    · subst r
      simp [n, diagonalUnit_val, transvectionUnit, Matrix.transvection, hlt.ne']
    · simp [n, diagonalUnit_val, transvectionUnit, Matrix.transvection, Ne.symm h]
  refine ⟨c, ?_, ?_⟩
  · intro r
    have hd : diagonalUnit m r c = diagonalUnit m (s r) u := by
      apply Units.ext
      change ((P s)⁻¹ * u.val * P s) r r = u.val (s r) (s r)
      calc
        _ = (P s * u.val * (P s)⁻¹) r r := by rw [hs]
        _ = _ := by
          simpa only [s, Equiv.swap_inv] using permutation_conjugate_entry (m + 1) F s u.val r r
    rw [hd]
    simp [u, hn, s]
  · change ((P s)⁻¹ * (n t).val) * b.val =
      ((P s)⁻¹ * ((n t).val * b.val * (n t').val⁻¹) * P s) * ((P s)⁻¹ * (n t').val)
    group

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
theorem ord_rootScale (i j : Fin (m + 1)) (b : B) :
    ord hϖ (rootScale i j b) = ord hϖ (diagonalUnit m j b) - ord hϖ (diagonalUnit m i b) := by
  exact congrArg Multiplicative.toAdd ((ordHom hϖ).map_div (diagonalUnit m j b) (diagonalUnit m i b))

include hϖ hq in
/-- The half modulus contributes `q ^ ord(λ)` when the inducing parameters
and the diagonal entries are both swapped. -/
theorem normalizedCharacter_swap_diagonal {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1) (b c : B)
    (hc : ∀ r, diagonalUnit m r c = diagonalUnit m (Equiv.swap i j r) b) :
    (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ) =
      (q : ℂ) ^ ord hϖ (rootScale i j b) * (normalizedCharacter hϖ m hq z c : ℂ) := by
  have hlt : i < j := by omega
  let s := Equiv.swap i j
  let e (r : Fin (m + 1)) := ord hϖ (diagonalUnit m r b)
  let wt (r : Fin (m + 1)) := (m : ℤ) - 2 * r.val
  have hs : (∑ r, wt r * (e (s r) - e r)) = 2 * (e j - e i) := by
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hlt.ne]
    · simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right, wt]
      have hcast : (j.val : ℤ) = i.val + 1 := by omega
      rw [hcast]
      ring
    · intro r _ hr
      have hi : r ≠ i := fun h => hr (by simp [h])
      have hj : r ≠ j := fun h => hr (by simp [h])
      simp [s, Equiv.swap_apply_of_ne_of_ne hi hj]
  simp only [mul_sub, Finset.sum_sub_distrib] at hs
  have he : -(∑ r, wt r * e r) =
      2 * ord hϖ (rootScale i j b) + -(∑ r, wt r * e (s r)) := by
    rw [ord_rootScale hϖ]
    change -(∑ r, wt r * e r) = 2 * (e j - e i) + -(∑ r, wt r * e (s r))
    linarith
  have hhalf : halfModulusCharacter hϖ m hq b =
      ((sqrtResidueUnit hq) ^ 2) ^ ord hϖ (rootScale i j b) *
        halfModulusCharacter hϖ m hq c := by
    change sqrtResidueUnit hq ^ (-(∑ r, wt r * e r)) =
      (sqrtResidueUnit hq ^ 2) ^ ord hϖ (rootScale i j b) *
        sqrtResidueUnit hq ^ (-(∑ r, wt r * ord hϖ (diagonalUnit m r c)))
    simp only [hc]
    change sqrtResidueUnit hq ^ (-(∑ r, wt r * e r)) =
      (sqrtResidueUnit hq ^ 2) ^ ord hϖ (rootScale i j b) *
        sqrtResidueUnit hq ^ (-(∑ r, wt r * e (s r)))
    rw [he, zpow_add, zpow_mul]
    norm_num
  have hind : inducingCharacter hϖ m (z ∘ Equiv.swap i j) b = inducingCharacter hϖ m z c := by
    simp only [inducingCharacter_apply, Function.comp_apply, hc]
    exact Fintype.prod_equiv s _ _ fun r => by simp [s]
  have hsq : (sqrtResidueUnit hq : ℂ) ^ 2 = (q : ℂ) := by
    rw [sqrtResidueUnit_val, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    exact Complex.ofReal_natCast q
  simp only [normalizedCharacter, MonoidHom.mul_apply, hhalf, hind, Units.val_mul,
    Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, hsq, mul_assoc]

/-- Before the Weyl swap of the inducing parameters, the character differs on
the same Borel element by the root ratio raised to minus the scaling order. -/
theorem normalizedCharacter_source_ratio {i j : Fin (m + 1)} (hne : i ≠ j) (b : B) :
    normalizedCharacter hϖ m hq z b =
      (z i / z j) ^ (-ord hϖ (rootScale i j b)) *
        normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b := by
  let s := Equiv.swap i j
  let e (r : Fin (m + 1)) := ord hϖ (diagonalUnit m r b)
  let a := z i / z j
  have hr : inducingCharacter hϖ m z b / inducingCharacter hϖ m (z ∘ s) b =
      a ^ (-ord hϖ (rootScale i j b)) := by
    simp only [inducingCharacter_apply, Function.comp_apply, ← Finset.prod_div_distrib, ← div_zpow]
    change (∏ r, (z r / z (s r)) ^ e r) = a ^ (-ord hϖ (rootScale i j b))
    rw [← Finset.prod_subset (Finset.subset_univ {i, j}), Finset.prod_pair hne]
    · simp only [s, Equiv.swap_apply_left, Equiv.swap_apply_right]
      have ha : z j / z i = a⁻¹ := by simp [a, div_eq_mul_inv]
      change a ^ e i * (z j / z i) ^ e j = _
      rw [ha, inv_zpow, ← zpow_neg, ← zpow_add, ord_rootScale hϖ]
      congr 1
      change e i + -e j = -(e j - e i)
      ring
    · intro r _ hr
      have hi : r ≠ i := fun h => hr (by simp [h])
      have hj : r ≠ j := fun h => hr (by simp [h])
      simp [s, Equiv.swap_apply_of_ne_of_ne hi hj]
  have hind : inducingCharacter hϖ m z b =
      a ^ (-ord hϖ (rootScale i j b)) * inducingCharacter hϖ m (z ∘ s) b := by
    rw [← hr]
    simp
  simp only [normalizedCharacter, MonoidHom.mul_apply, hind]
  exact mul_left_comm _ _ _

end Langlands.BaseChange.CyclicPrincipalSeriesSimpleBorelChange

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIntertwiningTail CyclicPrincipalSeriesSimpleBorelChange

/-- The affine change of coordinates under an upper triangular matrix has
the required inducing character after the adjacent swap. -/
def CyclicPrincipalSeriesSimpleBorelChangeStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (m : ℕ) {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
    (i j : Fin (m + 1)) (hij : j.val = i.val + 1)
    (b : upperTriangularSubgroup (m + 1) F) (t : F),
    ∃ c : upperTriangularSubgroup (m + 1) F,
      simpleRootPoint (by omega : i ≠ j) t * b.val = c.val *
        simpleRootPoint (by omega : i ≠ j) ((rootScale i j b : F) * t + rootShift i j b) ∧
      (normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b : ℂ) =
        (q : ℂ) ^ ord hϖ (rootScale i j b) * (normalizedCharacter hϖ m hq z c : ℂ) ∧
      normalizedCharacter hϖ m hq z b =
        (z i / z j) ^ (-ord hϖ (rootScale i j b)) *
          normalizedCharacter hϖ m hq (z ∘ Equiv.swap i j) b

theorem cyclicPrincipalSeriesSimpleBorelChange : CyclicPrincipalSeriesSimpleBorelChangeStatement.{u} := by
  intro F _ _ _ _ m ϖ hϖ q hq z i j hij b t
  obtain ⟨c, hc, h⟩ := exists_mul_simpleRootPoint hij b t
  exact ⟨c, h, normalizedCharacter_swap_diagonal hϖ hq z hij b c hc,
    normalizedCharacter_source_ratio hϖ hq z (by omega) b⟩

end Langlands.BaseChange
