import Langlands.Endoscopy.Classical.UnitaryLevi
import Langlands.Endoscopy.Classical.UnitaryJacquetCell

/-! # The Jacquet representative on the standard unitary Levi product -/

noncomputable section
namespace Langlands.Endoscopy.QuasiSplitUnitary
open GeneralLinear SelfDualBlocks NormalizedIntertwining
open SplitBC (Family size Index cutLabel cutLabel_monotone cutLabel_isSelfDual blockPos middlePos)
open SplitBC.LeviBlocks
open scoped Langlands.PadicField.CanonicalLocalField PadicPoints

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
  [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : Family) {n : ℕ}
  (c : EvenOrthogonal.Cuts n)

/-- The standard Levi product in the p-adic unitary group. -/
def standardLeviEquiv : (c.Blocks E.Carrier × points F E b (n - c.last)) ≃ₜ*
    (standardParabolic F E b c).M :=
  Levi.continuousProductEquiv (conjugation F E) (conjugation_sq F E) b c (continuous_conjugation F E)

theorem standardLeviEquiv_apply (a : c.Blocks E.Carrier) (h : points F E b (n - c.last)) :
    (standardLeviEquiv F E b c (a, h)).val.val =
      Levi.insertBlocks (conjugation F E) (conjugation_sq F E) b c (a, h.val) := rfl

/-- The pinned conjugate inverse transpose on every linear block. -/
def linearTwists : c.Blocks E.Carrier ≃ₜ* c.Blocks E.Carrier where
  toFun a k := glTwist (conjugation F E) _ (conjugation_sq F E) (a k)
  invFun a k := glTwist (conjugation F E) _ (conjugation_sq F E) (a k)
  left_inv a := funext fun k => glTwist_glTwist _ _ (conjugation_sq F E) (a k)
  right_inv a := funext fun k => glTwist_glTwist _ _ (conjugation_sq F E) (a k)
  map_mul' a a' := funext fun k => map_mul (glTwist _ _ _) (a k) (a' k)
  continuous_toFun := continuous_pi fun k =>
    (continuous_glTwist _ _ (conjugation_sq F E) (continuous_conjugation F E)).comp (continuous_apply k)
  continuous_invFun := continuous_pi fun k =>
    (continuous_glTwist _ _ (conjugation_sq F E) (continuous_conjugation F E)).comp (continuous_apply k)

theorem linearTwists_apply (a : c.Blocks E.Carrier) (k : c.ends) :
    linearTwists F E c a k = glTwist (conjugation F E) (c.width k) (conjugation_sq F E) (a k) := rfl

theorem linearTwists_involutive : Function.Involutive (linearTwists F E c) :=
  fun a => funext fun k => glTwist_glTwist _ _ (conjugation_sq F E) (a k)

/-- On each left block the long permutation moves the coordinates to the
reflected block in increasing order. -/
theorem longPerm_blockPos (k : c.ends) (i : Fin (c.width k)) :
    longPerm (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c) (blockPos b c k i) =
      (blockPos b c k i.rev).rev := by
  let lab := cutLabel b c
  have hm : Monotone lab := cutLabel_monotone c
  let y := blockPos b c k i
  have h (j : Fin (c.width k)) : ∃ l : Fin (c.width k),
      c.start k + l.val = blockStart lab y + blockEnd lab y - 1 - (c.start k + j.val) := by
    have hj : lab (blockPos b c k j) = lab y := (cutLabel_blockPos c k j).trans
      (cutLabel_blockPos c k i).symm
    obtain ⟨l, hl⟩ := exists_blockPos_of_cutLabel c ((lab_blockReverse hm (blockPos b c k j)).trans
      (cutLabel_blockPos c k j))
    refine ⟨l, ?_⟩
    have he := congrArg Fin.val hl
    rw [blockPos_val, val_blockReverse, blockStart_congr hj, blockEnd_congr hj, blockPos_val] at he
    exact he
  have hi := i.isLt
  obtain ⟨l, hl⟩ := h ⟨0, by omega⟩
  obtain ⟨r, hr⟩ := h ⟨c.width k - 1, by omega⟩
  have hmax := lt_blockEnd hm (blockPos b c k ⟨c.width k - 1, by omega⟩)
  rw [blockEnd_congr (show lab (blockPos b c k ⟨c.width k - 1, by omega⟩) = lab y from
    (cutLabel_blockPos c k _).trans (cutLabel_blockPos c k i).symm), blockPos_val] at hmax
  simp only at hl hr hmax
  rw [longPerm_apply]
  apply congrArg Fin.rev
  apply Fin.ext
  change (blockReverse lab hm y).val = _
  rw [val_blockReverse, blockPos_val c k i.rev, Fin.val_rev]
  change blockStart lab y + blockEnd lab y - 1 - (c.start k + i.val) = _
  omega

private theorem rev_blockPos_rev_val (k : c.ends) (i : Fin (c.width k)) :
    (blockPos b c k i.rev).rev.val = size b n - k.val + i.val := by
  have := (c.bounds k k.2).2
  have := SplitBC.two_mul_le_size b n
  have hi := i.isLt
  rw [Fin.val_rev, blockPos_val, Fin.val_rev]
  have hk := width_eq c k
  omega

/-- The signs of the Tits lift cancel on each diagonal block. -/
theorem long_inv_conj_entry {d : ℕ} (lab : Fin d → ℤ) (hm : Monotone lab)
    (hr : IsSelfDual lab) (g : GeneralLinear d E.Carrier) {i j : Fin d} (hij : lab i = lab j) :
    ((long E lab hm hr)⁻¹ * g * long E lab hm hr) i j =
      g (longPerm lab hm hr i) (longPerm lab hm hr j) := by
  let w := long E lab hm hr
  let τ := longPerm lab hm hr
  have ht : titsDiagonalEntry E τ i = titsDiagonalEntry E τ j := by
    simp only [titsDiagonalEntry, τ, long_exponent, blockEnd_congr hij]
  have he := titsLift_conj_entry (F := E) τ (w⁻¹ * g * w) i j
  change (w * (w⁻¹ * g * w) * w⁻¹) (τ i) (τ j) = _ at he
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel,
    mul_one, ht, mul_comm (titsDiagonalEntry E τ j), mul_assoc, titsDiagonalEntry_mul_self,
    mul_one] at he
  exact he.symm

theorem long_inv_conj_mem_levi (m : (standardParabolic F E b c).M) :
    (jacquetCell F E b c).long⁻¹ * m.val * (jacquetCell F E b c).long ∈
      (standardParabolic F E b c).M :=
  (long_isReversing E (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c)).conj_mem_leviSubgroup
    (cutLabel_monotone c) (g := m.val.val) m.2

/-- The inverse-conjugation convention for the Weyl action on inducing data.
There is no extra conjugation on the middle unitary factor. -/
theorem long_inv_conj_standardLevi (a : c.Blocks E.Carrier) (h : points F E b (n - c.last)) :
    (jacquetCell F E b c).long⁻¹ * (standardLeviEquiv F E b c (a, h)).val *
      (jacquetCell F E b c).long =
    (standardLeviEquiv F E b c (linearTwists F E c a, h)).val := by
  let q : (standardParabolic F E b c).M := ⟨_, long_inv_conj_mem_levi F E b c
    (standardLeviEquiv F E b c (a, h))⟩
  suffices hq : q = standardLeviEquiv F E b c (linearTwists F E c a, h) from congrArg Subtype.val hq
  let w := long E (cutLabel b c) (cutLabel_monotone c) (cutLabel_isSelfDual c)
  let g := Levi.insertBlocks (conjugation F E) (conjugation_sq F E) b c (a, h.val)
  apply (standardLeviEquiv F E b c).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  refine Prod.ext (funext fun k => Units.ext (Matrix.ext fun i j => ?_))
    (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))
  · change (w⁻¹ * g * w) (blockPos b c k i) (blockPos b c k j) =
      glTwist (conjugation F E) _ (conjugation_sq F E) (a k) i j
    have he := (cutLabel_blockPos (b := b) c k i).trans (cutLabel_blockPos (b := b) c k j).symm
    unfold w g
    rw [long_inv_conj_entry E _ _ _ _ he, longPerm_blockPos, longPerm_blockPos,
      Levi.insertBlocks_right, rev_blockPos_rev_val, rev_blockPos_rev_val, glTwist_entry,
      pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  · change (w⁻¹ * g * w) (middlePos b c i) (middlePos b c j) = h.val i j
    have hi := cutLabel_middlePos (b := b) c i
    have hj := cutLabel_middlePos (b := b) c j
    unfold w g
    rw [long_inv_conj_entry E _ _ _ _ (hi.trans hj.symm),
      (longPerm_eq_self_iff _ _ _).mpr hi, (longPerm_eq_self_iff _ _ _).mpr hj,
      Levi.insertBlocks_middle]

/-- Forward conjugation has the same action on the Levi. -/
theorem long_conj_standardLevi (a : c.Blocks E.Carrier) (h : points F E b (n - c.last)) :
    (jacquetCell F E b c).long * (standardLeviEquiv F E b c (a, h)).val *
      (jacquetCell F E b c).long⁻¹ =
    (standardLeviEquiv F E b c (linearTwists F E c a, h)).val := by
  have he := long_inv_conj_standardLevi F E b c (linearTwists F E c a) h
  rw [linearTwists_involutive F E c a] at he
  rw [← he, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_assoc, mul_inv_cancel, mul_one]

end Langlands.Endoscopy.QuasiSplitUnitary
