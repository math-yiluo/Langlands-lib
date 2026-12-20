import Langlands.Endoscopy.Classical.UnitaryParabolic
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Representation.NormalizedIntertwining.CocycleWeyl
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # The pinned Jacquet representative for quasi-split unitary groups

The absolute pinning has simple root vectors `Eᵢ,ᵢ₊₁`. We check the simple reflections
and a reduced expression for the signed-permutation lift. Its specialization to the
product of the two longest permutations is fixed by the unitary descent involution.
-/

noncomputable section
namespace Langlands.Endoscopy.QuasiSplitUnitary

open GeneralLinear SelfDualBlocks NormalizedIntertwining
open scoped _root_.Matrix

universe u v
variable {p : ℕ} [Fact p.Prime] (E : PadicField.{v} p) {d : ℕ}

theorem lift_entry (w : Equiv.Perm (Fin d)) (i j : Fin d) :
    titsLift E w i j = if i = w j then (-1 : E.Carrier) ^ titsExponent w j else 0 := by
  change ((permutation d E.Carrier w).val *
    Matrix.diagonal (fun y => (-1 : E.Carrier) ^ titsExponent w y)) i j = _
  rw [Matrix.mul_diagonal]
  change permutation d E.Carrier w i j * _ = _
  simp [permutation_entry, eq_comm (a := w j), ite_mul]

private theorem exponent_swap {i j : Fin d} (h : i.val + 1 = j.val) (y : Fin d) :
    titsExponent (Equiv.swap i j) y = if y = i then 1 else 0 := by
  have he : (Finset.univ.filter fun z => y < z ∧ Equiv.swap i j z < Equiv.swap i j y) =
      if y = i then {j} else ∅ := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← mem_permutationInversions_iff d (Equiv.swap i j) (y, z), permutationInversions_adjacentSwap h]
    split <;> simp_all
  rw [titsExponent, he]
  split <;> simp

/-- The rank-one factors for the positive and negative matrix units of an adjacent pair. -/
def simpleLift (ij : Fin d × Fin d) : Matrix (Fin d) (Fin d) E.Carrier :=
  Matrix.transvection ij.1 ij.2 1 * Matrix.transvection ij.2 ij.1 (-1) *
    Matrix.transvection ij.1 ij.2 1

theorem lift_swap {i j : Fin d} (h : i.val + 1 = j.val) :
    (titsLift E (Equiv.swap i j)).val = simpleLift E (i, j) := by
  have hij : i ≠ j := by omega
  ext x y
  rw [lift_entry, exponent_swap h]
  simp only [simpleLift]
  by_cases hi : y = i
  · subst y
    simp only [Equiv.swap_apply_left, ite_true, pow_one, Matrix.mul_transvection_apply_of_ne _ _ _ _ hij,
      Matrix.mul_transvection_apply_same]
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, hij.symm, eq_comm (a := i) (b := x)]
    split_ifs <;> ring
  by_cases hj : y = j
  · subst y
    simp only [Equiv.swap_apply_right, ite_eq_right hi, pow_zero, Matrix.mul_transvection_apply_same,
      Matrix.mul_transvection_apply_of_ne _ _ _ _ hi]
    simp [Matrix.transvection, Matrix.one_apply, Matrix.single_apply, hij.symm, eq_comm (a := i) (b := x)]
  · simp only [Equiv.swap_apply_of_ne_of_ne hi hj, ite_eq_right hi, pow_zero,
      Matrix.mul_transvection_apply_of_ne _ _ _ _ hj, Matrix.mul_transvection_apply_of_ne _ _ _ _ hi]
    simp [Matrix.transvection, Matrix.one_apply, Ne.symm hj]

/-- A reduced expression with the pinning convention checked on each simple factor. -/
theorem lift_reduced (w : Equiv.Perm (Fin d)) :
    ∃ l : List (Fin d × Fin d), (∀ a ∈ l, a.1.val + 1 = a.2.val) ∧
      l.length = permutationInversionCount d w ∧ (l.map (fun a => Equiv.swap a.1 a.2)).prod = w ∧
      (l.map (simpleLift E)).prod = (titsLift E w).val := by
  by_cases hw : w = 1
  · subst w
    refine ⟨[], by simp, by simp [permutationInversionCount_one], by simp, ?_⟩
    ext i j
    have he : titsExponent (1 : Equiv.Perm (Fin d)) j = 0 := by
      rw [titsExponent, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro y hy
      exact lt_asymm (Finset.mem_filter.mp hy).2.1 (Finset.mem_filter.mp hy).2.2
    simp [lift_entry, Matrix.one_apply, he]
  obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hw
  let s := Equiv.swap i j
  have hdrop : permutationInversionCount d (w * s) + 1 = permutationInversionCount d w :=
    permutationInversionCount_mul_simpleReflection hij.symm hd
  have hs : w * s * s = w := by simp [s, mul_assoc]
  have hadd : permutationInversionCount d (w * s * s) = permutationInversionCount d (w * s) +
      permutationInversionCount d s := by
    rw [hs, show permutationInversionCount d s = 1 from permutationInversionCount_simpleReflection
      hij.symm, hdrop]
  obtain ⟨l, hl, hc, hp, hL⟩ := lift_reduced (w * s)
  refine ⟨l ++ [(i, j)], ?_, by simp [hc, hdrop], ?_, ?_⟩
  · intro a ha
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact hl a ha
    · exact hij.symm
  · simpa only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hp] using hs
  · rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, hL,
      ← lift_swap E hij.symm, ← Units.val_mul, ← titsLift_mul_of_length_additive E hadd, hs]
termination_by permutationInversionCount d w
decreasing_by exact Nat.lt_of_succ_le hdrop.le

variable (lab : Fin d → ℤ) (hm : Monotone lab) (hr : IsSelfDual lab)

/-- The longest permutation in the block Levi, reversing each interval separately. -/
def leviLongest : Equiv.Perm (Fin d) :=
  ⟨blockReverse lab hm, blockReverse lab hm, blockReverse_blockReverse hm,
    blockReverse_blockReverse hm⟩

theorem leviLongest_strictAntiOn {i j : Fin d} (h : lab i = lab j) (hij : i < j) :
    leviLongest lab hm j < leviLongest lab hm i := by
  change blockReverse lab hm j < blockReverse lab hm i
  rw [Fin.lt_def, val_blockReverse, val_blockReverse, blockStart_congr h, blockEnd_congr h]
  have := lt_blockEnd hm j
  omega

theorem longPerm_eq : longPerm lab hm hr = Fin.revPerm * leviLongest lab hm := by
  ext j
  rfl

/-- The inverted positive roots are precisely those outside the Levi. -/
theorem longPerm_inversion (i j : Fin d) :
    i < j ∧ longPerm lab hm hr j < longPerm lab hm hr i ↔ lab i < lab j := by
  constructor
  · rintro ⟨hij, h⟩
    apply lt_of_le_of_ne (hm hij.le)
    intro he
    exact lt_asymm (Fin.rev_lt_rev.mp h) (leviLongest_strictAntiOn lab hm he hij)
  · intro h
    refine ⟨lt_of_not_ge (fun h' => h.not_ge (hm h')), lt_of_not_ge fun h' => ?_⟩
    have hl := hm h'
    rw [lab_longPerm hm hr, lab_longPerm hm hr] at hl
    omega

theorem long_exponent (j : Fin d) :
    titsExponent (longPerm lab hm hr) j = d - blockEnd lab j := by
  simp only [titsExponent, longPerm_inversion lab hm hr]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun k => lab k ≤ lab j)
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at h
  unfold blockEnd
  omega

/-- Tits representative of the full reversal times the blockwise reversal. -/
def long : GeneralLinear d E.Carrier := titsLift E (longPerm lab hm hr)

theorem long_entry (i j : Fin d) :
    long E lab hm hr i j = if i = longPerm lab hm hr j then
      (-1 : E.Carrier) ^ (d - blockEnd lab j) else 0 := by
  rw [long, lift_entry, long_exponent]

theorem long_isReversing : IsReversing lab (long E lab hm hr) := by
  have he : long E lab hm hr = monomial (longPerm lab hm hr)
      (fun j => (-1 : E.Carrierˣ) ^ (d - blockEnd lab j)) := by
    ext i j
    rw [long_entry, monomial_apply]
    simp
  rw [he]
  exact monomial_isReversing _ _ (lab_longPerm hm hr)

theorem long_mem_groupOf {K : Type u} [Field K] [Algebra K E.Carrier]
    (σ : E.Carrier ≃ₐ[K] E.Carrier) (hσ : σ * σ = 1) :
    long E lab hm hr ∈ groupOf σ d := by
  rw [mem_groupOf_iff_fixed σ hσ, long, TwistedGL.glTwist_titsLift]
  congr 1
  ext j
  rw [TwistedGL.thetaWeyl_apply, longPerm_rev hm hr, Fin.rev_rev]

theorem long_mem_integral (O : Subring E.Carrier) :
    long E lab hm hr ∈ GeneralLinearGroup.integralSubgroup (Fin d) O :=
  titsLift_mem_integralSubgroup O _

end Langlands.Endoscopy.QuasiSplitUnitary
