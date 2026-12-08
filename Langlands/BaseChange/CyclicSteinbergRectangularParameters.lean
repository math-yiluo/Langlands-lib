import Langlands.BaseChange.CyclicSteinbergParameters
import Langlands.BaseChange.CyclicPrincipalSeriesBlockReversalImage
import Langlands.BaseChange.ParahoricBlockReduction

/-!
# Rectangular parameters and the column parahoric

Reindex the rectangular Weyl model to the actual ordered matrix indices.
The row reversal, parameter ratios and cyclic shift retain their formulas.
The column partition is the standard parahoric with equal block sizes.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.BushnellKutzko.SplitTypeJacquet

universe u

namespace Langlands.BaseChange.CyclicSteinbergRectangularParameters

open CyclicSteinbergParameters CyclicSteinbergWeylSupport
open CyclicPrincipalSeriesBlockReversalImage

variable {n n' r d : ℕ}

/-- Transport a permutation of the ordered finite index across equality of
the ranks. -/
def rankPermutation (h : n = n') : Equiv.Perm (Fin n) ≃* Equiv.Perm (Fin n') := by
  cases h
  exact MulEquiv.refl _

theorem rankPermutation_apply (h : n = n') (w : Equiv.Perm (Fin n)) (i : Fin n) :
    rankPermutation h w (finCongr h i) = finCongr h (w i) := by
  subst n'
  rfl

theorem rowNumber_eq_div (i : Fin (r * d)) :
    ((finProdFinEquiv : Fin r × Fin d ≃ Fin (r * d)).symm i).1.val = i.val / d := by
  obtain ⟨⟨h, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  change h.val = (k.val + d * h.val) / d
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt k.isLt)),
    Nat.div_eq_of_lt k.isLt, zero_add]

theorem columnNumber_eq_div (i : Fin (r * d)) :
    ((columnEquiv r d).symm i).1.val = i.val / r := by
  obtain ⟨⟨k, h⟩, rfl⟩ := (columnEquiv r d).surjective i
  rw [Equiv.symm_apply_apply]
  change k.val = (h.val + r * k.val) / r
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero (Nat.ne_zero_of_lt h.isLt)),
    Nat.div_eq_of_lt h.isLt, zero_add]

/-- The row reversal after identifying the rectangular index with the
matrix index. -/
def rectangularReversal (h : n = r * d) : Equiv.Perm (Fin n) :=
  (rankPermutation h).symm (reverseRows r d)

/-- The cyclic row shift after identifying the rectangular index with the
matrix index. -/
def rectangularRotation (h : n = r * d) : Equiv.Perm (Fin n) :=
  (rankPermutation h).symm (rowRotation r d)

theorem rectangularReversal_apply (h : n = r * d) (i : Fin n) :
    finCongr h (rectangularReversal h i) = reverseRows r d (finCongr h i) := by
  rw [← rankPermutation_apply, rectangularReversal, MulEquiv.apply_symm_apply]

theorem rectangularRotation_inv_apply (h : n = r * d) (i : Fin n) :
    finCongr h ((rectangularRotation h)⁻¹ i) = (rowRotation r d)⁻¹ (finCongr h i) := by
  rw [← rankPermutation_apply, map_inv, rectangularRotation, MulEquiv.apply_symm_apply]

theorem rectangularReversal_preserves_rows (h : n = r * d) (i : Fin n) :
    (rectangularReversal h i).val / d = i.val / d := by
  change (finCongr h (rectangularReversal h i)).val / d = (finCongr h i).val / d
  rw [rectangularReversal_apply, ← rowNumber_eq_div, ← rowNumber_eq_div]
  obtain ⟨⟨j, k⟩, hk⟩ := finProdFinEquiv.surjective (finCongr h i)
  rw [← hk, reverseRows_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem rectangularReversal_decreasing (h : n = r * d) {i j : Fin n}
    (hij : i < j) (hr : i.val / d = j.val / d) :
    rectangularReversal h j < rectangularReversal h i := by
  change finCongr h (rectangularReversal h j) < finCongr h (rectangularReversal h i)
  rw [rectangularReversal_apply, rectangularReversal_apply]
  change (finCongr h i).val / d = (finCongr h j).val / d at hr
  change finCongr h i < finCongr h j at hij
  obtain ⟨⟨a, k⟩, hk⟩ := finProdFinEquiv.surjective (finCongr h i)
  obtain ⟨⟨a', k'⟩, hk'⟩ := finProdFinEquiv.surjective (finCongr h j)
  rw [← rowNumber_eq_div, ← rowNumber_eq_div, ← hk, ← hk',
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr
  have he : a = a' := Fin.ext hr
  subst a'
  rw [← hk, ← hk'] at hij ⊢
  have hkk' : k < k' := by
    change k.val + d * a.val < k'.val + d * a.val at hij
    omega
  rw [reverseRows_apply, reverseRows_apply]
  have hrev : k'.rev.val < k.rev.val := Fin.rev_lt_rev.mpr hkk'
  change k'.rev.val + d * a.val < k.rev.val + d * a.val
  omega

private theorem parameter_ne_zero (q scale : ℝ) (hq : 0 < q) (hs : 0 < scale)
    (ζ : ℂˣ) (i : Fin (r * d)) : parameter q scale (ζ : ℂ) i ≠ 0 := by
  let e := (finProdFinEquiv : Fin r × Fin d ≃ Fin (r * d)).symm i
  change (ζ : ℂ) ^ e.1.val * ((scale : ℂ) * (q : ℂ) ^ e.2.val) ≠ 0
  exact mul_ne_zero (pow_ne_zero _ ζ.ne_zero)
    (mul_ne_zero (by exact_mod_cast hs.ne') (pow_ne_zero _ (by exact_mod_cast hq.ne')))

/-- The V.5 rectangular parameters as complex units on the actual matrix
index. -/
def rectangularParameters (h : n = r * d) (q scale : ℝ) (hq : 0 < q)
    (hs : 0 < scale) (ζ : ℂˣ) (i : Fin n) : ℂˣ :=
  Units.mk0 (parameter q scale (ζ : ℂ) (finCongr h i)) (parameter_ne_zero q scale hq hs ζ _)

theorem rectangularParameters_injective (h : n = r * d) {q scale : ℝ} (hq : 1 < q)
    (hs : 0 < scale) {ζ : ℂˣ} (hζ : IsPrimitiveRoot (ζ : ℂ) r) :
    Function.Injective (rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ) := by
  intro i j hij
  exact (finCongr h).injective (parameter_injective hq hs hζ (congrArg Units.val hij))

theorem rectangularParameters_regular (h : n = r * d) {q scale : ℝ} (hq : 1 < q)
    (hs : 0 < scale) {ζ : ℂˣ} (hζ : IsPrimitiveRoot (ζ : ℂ) r) {i j : Fin n} (hij : i < j) :
    (rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ i : ℂ) ≠
      (q : ℂ) * (rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ j : ℂ) :=
  parameter_ne_q_mul_of_lt hq hs hζ (show finCongr h i < finCongr h j from hij)

theorem rectangularParameters_consecutive (h : n = r * d) {q scale : ℝ} (hq : 1 < q)
    (hs : 0 < scale) {ζ : ℂˣ} (hζ : IsPrimitiveRoot (ζ : ℂ) r) {i j : Fin n}
    (hij : j.val = i.val + 1) (hr : i.val / d = j.val / d) :
    (rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ j : ℂ) =
      (q : ℂ) * (rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ i : ℂ) := by
  change parameter q scale (ζ : ℂ) (finCongr h j) =
    (q : ℂ) * parameter q scale (ζ : ℂ) (finCongr h i)
  apply (parameter_eq_q_mul_iff hq hs hζ _ _).mpr
  change (finCongr h i).val / d = (finCongr h j).val / d at hr
  change (finCongr h j).val = (finCongr h i).val + 1 at hij
  obtain ⟨⟨a, k⟩, hk⟩ := finProdFinEquiv.surjective (finCongr h i)
  obtain ⟨⟨a', k'⟩, hk'⟩ := finProdFinEquiv.surjective (finCongr h j)
  rw [← rowNumber_eq_div, ← rowNumber_eq_div, ← hk, ← hk',
    Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr
  have he : a = a' := Fin.ext hr
  subst a'
  rw [← hk, ← hk', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [← hk, ← hk'] at hij
  change k'.val + d * a.val = k.val + d * a.val + 1 at hij
  refine ⟨rfl, ?_⟩
  change k'.val = k.val + 1
  omega

theorem rectangularParameters_shift (h : n = r * d) {q scale : ℝ} (hq : 0 < q)
    (hs : 0 < scale) {ζ : ℂˣ} (hζ : IsPrimitiveRoot (ζ : ℂ) r) (i : Fin n) :
    rectangularParameters h q scale hq hs ζ ((rectangularRotation h)⁻¹ i) =
      ζ * rectangularParameters h q scale hq hs ζ i := by
  apply Units.ext
  change parameter q scale (ζ : ℂ) (finCongr h ((rectangularRotation h)⁻¹ i)) =
    (ζ : ℂ) * parameter q scale (ζ : ℂ) (finCongr h i)
  rw [rectangularRotation_inv_apply, parameter_rowRotation_inv q scale hζ.pow_eq_one]

section Parahoric

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "I" => OpenSubgroup.toSubgroup (rotationParahoric hπ (BlockShape.singletons (m + 1)))

/-- The column-parahoric shape \((r)^d\) at rectangular rank. -/
abbrev columnShape (h : m + 1 = r * d) (hr : 0 < r) : BlockShape (m + 1) :=
  blockRepeat hr ((Nat.mul_comm d r).trans h.symm)

theorem blkOf_columnShape (h : m + 1 = r * d) (hr : 0 < r) (i : Fin (m + 1)) :
    blkOf (columnShape h hr) i = ((columnEquiv r d).symm (finCongr h i)).1.val := by
  rw [blkOf, columnShape, blockIndex_blockRepeat, columnNumber_eq_div]
  rfl

theorem iwahori_le_columnParahoric (h : m + 1 = r * d) (hr : 0 < r) :
    I ≤ (rotationParahoric hπ (columnShape h hr)).toSubgroup := by
  let A := columnShape h hr
  have hblk (i : Fin (m + 1)) : blkOf A i = i.val / r :=
    (blkOf_columnShape h hr i).trans (columnNumber_eq_div (finCongr h i))
  have he {x : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
      (hx : InOrd (blkOf (BlockShape.singletons (m + 1))) x) : InOrd (blkOf A) x := by
    obtain ⟨h₁, h₂⟩ := (IwahoriSliceTrace.inOrd_singletons_iff x).mp hx
    refine fun i j => ⟨h₁ i j, fun hij => h₂ i j ?_⟩
    rw [hblk, hblk] at hij
    exact lt_of_not_ge (fun he => hij.not_ge (Nat.div_le_div_right he))
  intro g hg
  exact ⟨he hg.1, he hg.2⟩

theorem permutation_mem_columnParahoric (h : m + 1 = r * d) (hr : 0 < r)
    (w : Equiv.Perm (Fin (m + 1))) (hw : ∀ i, (w i).val / r = i.val / r) :
    GeneralLinear.permutation (m + 1) F w ∈ rotationParahoric hπ (columnShape h hr) := by
  let A := columnShape h hr
  have hblk (i : Fin (m + 1)) : blkOf A i = i.val / r :=
    (blkOf_columnShape h hr i).trans (columnNumber_eq_div (finCongr h i))
  have hIn (p : Equiv.Perm (Fin (m + 1))) (hp : ∀ i, (p i).val / r = i.val / r) :
      InOrd (blkOf A) (GeneralLinear.permutation (m + 1) F p : Matrix _ _ F) := by
    intro i j
    rw [permutation_entry]
    by_cases hji : p j = i
    · refine ⟨by simp [hji], fun hlt => ?_⟩
      rw [hblk, hblk, ← hji, hp] at hlt
      exact (lt_irrefl _ hlt).elim
    · simp [hji]
  have hwi (i : Fin (m + 1)) : (w⁻¹ i).val / r = i.val / r := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using (hw (w⁻¹ i)).symm
  exact ⟨hIn w hw, by simpa only [← map_inv] using hIn w⁻¹ hwi⟩

end Parahoric

end Langlands.BaseChange.CyclicSteinbergRectangularParameters

namespace Langlands.BaseChange

open CyclicSteinbergRectangularParameters

/-- The rectangular inducing tuple is regular and has the prescribed
consecutive ratios and cyclic shift on the actual ordered indices. -/
def CyclicSteinbergRectangularParametersStatement : Prop :=
  ∀ (n r d : ℕ) (h : n = r * d) (q scale : ℝ) (hq : 1 < q) (hs : 0 < scale)
    (ζ : ℂˣ), IsPrimitiveRoot (ζ : ℂ) r →
    let z := rectangularParameters h q scale (zero_lt_one.trans hq) hs ζ
    Function.Injective z ∧
      (∀ i j, i < j → (z i : ℂ) ≠ (q : ℂ) * (z j : ℂ)) ∧
      (∀ i j, j.val = i.val + 1 → i.val / d = j.val / d → (z j : ℂ) = (q : ℂ) * (z i : ℂ)) ∧
      (∀ i, z ((rectangularRotation h)⁻¹ i) = ζ * z i)

theorem cyclicSteinbergRectangularParameters : CyclicSteinbergRectangularParametersStatement := by
  intro n r d h q scale hq hs ζ hζ z
  exact ⟨rectangularParameters_injective h hq hs hζ,
    fun _ _ => rectangularParameters_regular h hq hs hζ,
    fun _ _ => rectangularParameters_consecutive h hq hs hζ,
    rectangularParameters_shift h (zero_lt_one.trans hq) hs hζ⟩

end Langlands.BaseChange
