import Langlands.BaseChange.CyclicFiniteHeckeCommutation
import Langlands.BaseChange.CyclicRotationIntertwiningCovariance

/-!
# Torus coordinate operators from Hecke words and rotation

The words combining the finite simple operators and the rotation act on
the identity coordinate vector by its inducing parameters.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesTorusCoordinates

open CyclicFiniteHeckeCommutation CyclicPrincipalSeriesNormalizedSimple
open CyclicRotationIntertwiningCovariance

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "EndW" => Module.End ℂ (W → ℂ)

/-- The coordinate vector supported at a given Weyl element. -/
def coordinateVector (v : W) : W → ℂ :=
  fun w => if w = v then 1 else 0

private def adjacentSwap (i : Fin m) : W := Equiv.swap i.castSucc i.succ

private def leftGenerator (q : ℂ) (i : Fin m) : EndW := leftSimple q i.castSucc i.succ

private def rightGenerator (q : ℂ) (i : Fin m) : EndW := rightSimple q i.castSucc i.succ

private def leftInverse (q : ℂ) (i : Fin m) : EndW :=
  q⁻¹ • (leftGenerator q i - (q - 1) • 1)

private theorem invert_invert (x : W → ℂ) : invertCoordinates (invertCoordinates x) = x := by
  funext w
  change x ((w⁻¹)⁻¹) = x w
  rw [inv_inv]

private theorem leftGenerator_sq (q : ℂ) (i : Fin m) :
    leftGenerator q i * leftGenerator q i = (q - 1) • leftGenerator q i + q • 1 := by
  apply LinearMap.ext
  intro x
  simp only [leftGenerator, leftSimple, Module.End.mul_apply, invert_invert,
    rightSimple_apply_apply q (Fin.castSucc_lt_succ (i := i)).ne, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]

private theorem leftInverse_mul_leftGenerator (q : ℂ) (hq : q ≠ 0) (i : Fin m) :
    leftInverse q i * leftGenerator q i = 1 := by
  rw [leftInverse, Algebra.smul_mul_assoc, sub_mul, Algebra.smul_mul_assoc,
    one_mul, leftGenerator_sq, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hq, one_smul]

private theorem rightGenerator_coordinateVector (q : ℂ) (i : Fin m) (v : W)
    (hv : v i.castSucc < v i.succ) :
    rightGenerator q i (coordinateVector v) = coordinateVector (v * adjacentSwap i) := by
  let s := adjacentSwap i
  have hs : s * s = 1 := Equiv.swap_mul_self _ _
  have hvv : v * s ≠ v := by
    intro he
    have h := congrArg (fun w : W => w i.castSucc) he
    simp only [s, adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h
    exact hv.ne h.symm
  funext w
  change rightSimple q i.castSucc i.succ (coordinateVector v) w = coordinateVector (v * s) w
  rw [rightSimple_apply]
  change (if w i.castSucc < w i.succ then q * coordinateVector v (w * s)
    else coordinateVector v (w * s) + (q - 1) * coordinateVector v w) = _
  by_cases hw : w = v * s
  · subst w
    have hd : ¬ (v * s) i.castSucc < (v * s) i.succ := by
      simpa only [s, adjacentSwap, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using hv.not_gt
    rw [ite_eq_right hd, mul_assoc v s s, hs, mul_one]
    simp [coordinateVector, hvv]
  · have hnot : w * s ≠ v := by
      intro he
      apply hw
      rw [← he, mul_assoc, hs, mul_one]
    by_cases hwv : w = v
    · subst w
      simp [coordinateVector, hv, hnot, hw]
    · simp [coordinateVector, hw, hwv, hnot]

private theorem invert_coordinateVector (v : W) :
    invertCoordinates (coordinateVector v) = coordinateVector v⁻¹ := by
  funext w
  change (if w⁻¹ = v then (1 : ℂ) else 0) = if w = v⁻¹ then 1 else 0
  have h : w⁻¹ = v ↔ w = v⁻¹ := by
    rw [← inv_inv v, inv_inj, inv_inv]
  simp only [h]

private theorem leftGenerator_coordinateVector_one (q : ℂ) (i : Fin m) :
    leftGenerator q i (coordinateVector 1) = rightGenerator q i (coordinateVector 1) := by
  have h := rightGenerator_coordinateVector q i (1 : W) Fin.castSucc_lt_succ
  change invertCoordinates (rightGenerator q i (invertCoordinates (coordinateVector 1))) = _
  rw [invert_coordinateVector, inv_one, h, one_mul, invert_coordinateVector,
    show (adjacentSwap i)⁻¹ = adjacentSwap i from Equiv.swap_inv _ _]

private def leftWord (q : ℂ) (l : List (Fin m)) : EndW :=
  (l.map (leftGenerator q)).prod

private def inverseLeftWord (q : ℂ) (l : List (Fin m)) : EndW :=
  (l.reverse.map (leftInverse q)).prod

private theorem inverseLeftWord_mul_leftWord (q : ℂ) (hq : q ≠ 0) (l : List (Fin m)) :
    inverseLeftWord q l * leftWord q l = 1 := by
  induction l with
  | nil => simp [inverseLeftWord, leftWord]
  | cons i l ih =>
    simp only [inverseLeftWord, leftWord, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, ← mul_assoc (leftInverse q i),
      leftInverse_mul_leftGenerator q hq i, one_mul]
    exact ih

private theorem leftWord_mul_rightGenerator (q : ℂ) (l : List (Fin m)) (i : Fin m) :
    leftWord q l * rightGenerator q i = rightGenerator q i * leftWord q l := by
  induction l with
  | nil => simp [leftWord]
  | cons j l ih =>
    have h : leftGenerator q j * rightGenerator q i = rightGenerator q i * leftGenerator q j :=
      leftSimple_mul_rightSimple q rfl rfl
    change (leftGenerator q j * leftWord q l) * rightGenerator q i =
      rightGenerator q i * (leftGenerator q j * leftWord q l)
    rw [mul_assoc, ih, ← mul_assoc (leftGenerator q j), h, mul_assoc]

private theorem leftWord_append_coordinateVector (q : ℂ) (l : List (Fin m)) (i : Fin m) :
    leftWord q (l ++ [i]) (coordinateVector 1) =
      rightGenerator q i (leftWord q l (coordinateVector 1)) := by
  have h : leftWord q (l ++ [i]) = leftWord q l * leftGenerator q i := by
    simp [leftWord, List.map_append, List.prod_append]
  rw [h, Module.End.mul_apply, leftGenerator_coordinateVector_one, ← Module.End.mul_apply,
    leftWord_mul_rightGenerator, Module.End.mul_apply]

private def prefixWord (k : ℕ) : List (Fin m) := (List.finRange m).take k

private def suffix (k : ℕ) : List (Fin m) := ((List.finRange m).drop k).reverse

private theorem prefix_succ {k : ℕ} (hk : k < m) :
    (prefixWord (m := m) (k + 1)) = prefixWord k ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange m).length := by simpa using hk
  simp [prefixWord, List.take_succ_eq_append_getElem hlen]

private theorem suffix_append {k : ℕ} (hk : k < m) :
    (suffix (m := m) k) = suffix (k + 1) ++ [⟨k, hk⟩] := by
  have hlen : k < (List.finRange m).length := by simpa using hk
  simp [suffix, List.drop_eq_getElem_cons hlen]

private def prefixPermutation (k : ℕ) : W := ((prefixWord (m := m) k).map adjacentSwap).prod

private theorem prefixPermutation_succ {k : ℕ} (hk : k < m) :
    prefixPermutation (m := m) (k + 1) = prefixPermutation k * adjacentSwap ⟨k, hk⟩ := by
  simp [prefixPermutation, prefix_succ hk, List.map_append, List.prod_append]

private theorem prefixPermutation_apply (k : ℕ) (hk : k ≤ m) (v : Fin (m + 1)) :
    (prefixPermutation k v).val =
      if v.val < k then v.val + 1 else if v.val = k then 0 else v.val := by
  induction k generalizing v with
  | zero =>
    change v.val = _
    simp only [Nat.not_lt_zero, ite_false]
    split_ifs with h
    · exact h
    · rfl
  | succ k ih =>
    have hkm : k < m := by omega
    let i : Fin m := ⟨k, hkm⟩
    rw [prefixPermutation_succ hkm, Equiv.Perm.mul_apply, ih (by omega)]
    change (if (adjacentSwap i v).val < k then (adjacentSwap i v).val + 1
      else if (adjacentSwap i v).val = k then 0 else (adjacentSwap i v).val) = _
    by_cases h₁ : v = i.castSucc
    · subst v
      simp only [adjacentSwap, Equiv.swap_apply_left, Fin.val_castSucc, Fin.val_succ, i]
      split_ifs <;> omega
    · by_cases h₂ : v = i.succ
      · subst v
        simp only [adjacentSwap, Equiv.swap_apply_right, Fin.val_castSucc, Fin.val_succ, i]
        split_ifs <;> omega
      · have hk₁ : v.val ≠ k := fun he => h₁ (Fin.ext he)
        have hk₂ : v.val ≠ k + 1 := fun he => h₂ (Fin.ext he)
        simp only [adjacentSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
        split_ifs <;> omega

private theorem prefixPermutation_top :
    prefixPermutation m = finRotate (m + 1) := by
  apply Equiv.ext
  intro v
  apply Fin.ext
  rw [prefixPermutation_apply _ le_rfl, coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

private theorem prefixPermutation_here (r : Fin (m + 1)) :
    prefixPermutation r.val r = 0 := by
  apply Fin.ext
  rw [prefixPermutation_apply _ (by have := r.isLt; omega)]
  simp

private theorem leftWord_prefix_coordinateVector (q : ℂ) (k : ℕ) (hk : k ≤ m) :
    leftWord q (prefixWord (m := m) k) (coordinateVector 1) =
      coordinateVector (prefixPermutation k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hkm : k < m := by omega
    let i : Fin m := ⟨k, hkm⟩
    rw [prefix_succ hkm, leftWord_append_coordinateVector, ih (by omega),
      prefixPermutation_succ hkm]
    have hcast : prefixPermutation k i.castSucc = 0 := prefixPermutation_here i.castSucc
    have hsucc : prefixPermutation k i.succ = i.succ := by
      apply Fin.ext
      rw [prefixPermutation_apply _ hkm.le]
      simp [i]
    rw [rightGenerator_coordinateVector q i _ (by rw [hcast, hsucc]; exact Fin.succ_pos _)]

private def suffixPermutation (k : ℕ) : W := (finRotate (m + 1))⁻¹ * prefixPermutation k

private theorem suffixPermutation_append {k : ℕ} (hk : k < m) :
    suffixPermutation (m := m) k = suffixPermutation (k + 1) * adjacentSwap ⟨k, hk⟩ := by
  simp only [suffixPermutation, prefixPermutation_succ hk, mul_assoc, adjacentSwap,
    Equiv.swap_mul_self, mul_one]

private theorem suffixPermutation_ascend {k : ℕ} (hk : k < m) :
    let i : Fin m := ⟨k, hk⟩
    suffixPermutation (k + 1) i.castSucc < suffixPermutation (k + 1) i.succ := by
  let i : Fin m := ⟨k, hk⟩
  have hi : prefixPermutation (k + 1) i.castSucc = i.succ := by
    apply Fin.ext
    rw [prefixPermutation_apply _ (by omega)]
    simp [i]
  have hj : prefixPermutation (k + 1) i.succ = 0 := prefixPermutation_here i.succ
  change (finRotate (m + 1))⁻¹ (prefixPermutation (k + 1) i.castSucc) <
    (finRotate (m + 1))⁻¹ (prefixPermutation (k + 1) i.succ)
  rw [hi, hj]
  have hpred : (finRotate (m + 1))⁻¹ i.succ = i.castSucc := by
    apply (finRotate (m + 1)).injective
    change (finRotate (m + 1)) ((finRotate (m + 1)).symm i.succ) = _
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [coe_finRotate_of_ne_last (Fin.ne_of_lt (by exact i.isLt))]
    rfl
  have hlast : (finRotate (m + 1))⁻¹ 0 = Fin.last m :=
    (finRotate (m + 1)).symm_apply_eq.mpr (finRotate_last (n := m)).symm
  rw [hpred, hlast]
  exact hk

private theorem leftWord_suffix_coordinateVector (q : ℂ) (k : ℕ) (hk : k ≤ m) :
    leftWord q (suffix (m := m) k) (coordinateVector 1) = coordinateVector (suffixPermutation k) := by
  refine Nat.decreasingInduction (motive := fun k _ =>
    leftWord q (suffix (m := m) k) (coordinateVector 1) = coordinateVector (suffixPermutation k))
    ?_ ?_ hk
  · intro l hl ih
    have hlt : l < m := by omega
    rw [suffix_append hlt, leftWord_append_coordinateVector, ih,
      rightGenerator_coordinateVector q ⟨l, hlt⟩ _ (suffixPermutation_ascend hlt),
      suffixPermutation_append hlt]
  · have he : suffixPermutation (m := m) m = 1 := by
      rw [suffixPermutation, prefixPermutation_top, inv_mul_cancel]
    rw [he, suffix, List.drop_eq_nil_of_le (by simp : (List.finRange m).length ≤ m),
      List.reverse_nil]
    rfl

private theorem rotationCoordinates_coordinateVector (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (v : W) :
    rotationCoordinates b z (coordinateVector v) =
      CyclicRotationIntertwiningCovariance.rotationWeight b z (v⁻¹ 0) •
        coordinateVector ((finRotate (m + 1))⁻¹ * v) := by
  let τ := finRotate (m + 1)
  funext w
  rw [rotationCoordinates_apply, Pi.smul_apply, smul_eq_mul]
  have he : finRotate (m + 1) * w = v ↔ w = (finRotate (m + 1))⁻¹ * v :=
    (eq_inv_mul_iff_mul_eq).symm
  simp only [coordinateVector, he]
  split_ifs with hw
  · subst w
    rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, finRotate_last]
  · rw [mul_zero, mul_zero]

/-- The torus word with one inducing parameter in position `i`. The simple
factors on either side of the rotation are the increasing prefix and the
inverse of the decreasing suffix. -/
def torusCoordinate (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (i : Fin (m + 1)) : EndW :=
  (b : ℂ) ^ ((m : ℤ) - 2 * (i.val : ℤ)) •
    (inverseLeftWord ((b : ℂ) ^ 2) (suffix i.val) * rotationCoordinates b z *
      leftWord ((b : ℂ) ^ 2) (prefixWord i.val))

/-- The torus word acts on the identity coordinate vector by the corresponding
inducing parameter. -/
theorem torusCoordinate_coordinateVector_one (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (i : Fin (m + 1)) :
    torusCoordinate b z i (coordinateVector 1) = (z i : ℂ) • coordinateVector 1 := by
  let q := (b : ℂ) ^ 2
  have hq : q ≠ 0 := pow_ne_zero _ b.ne_zero
  have hi : i.val ≤ m := by have := i.isLt; omega
  have hr : (prefixPermutation i.val)⁻¹ 0 = i :=
    (prefixPermutation i.val).symm_apply_eq.mpr (prefixPermutation_here i).symm
  have hs : coordinateVector (suffixPermutation i.val) =
      leftWord q (suffix i.val) (coordinateVector 1) :=
    (leftWord_suffix_coordinateVector q i.val hi).symm
  simp only [torusCoordinate, LinearMap.smul_apply, Module.End.mul_apply,
    leftWord_prefix_coordinateVector _ _ hi, rotationCoordinates_coordinateVector, hr, map_smul]
  change _ • (CyclicRotationIntertwiningCovariance.rotationWeight b z i • inverseLeftWord q (suffix i.val)
    (coordinateVector (suffixPermutation i.val))) = _
  rw [hs, ← Module.End.mul_apply, inverseLeftWord_mul_leftWord q hq, Module.End.one_apply,
    smul_smul, CyclicRotationIntertwiningCovariance.rotationWeight, ← mul_assoc, ← zpow_add₀ b.ne_zero,
    sub_add_sub_cancel, sub_self, zpow_zero, one_mul]

/-- The torus coordinate operator is transported through the simple rational
intertwiner when the inducing parameters are swapped. -/
theorem torusCoordinate_mul_normalizedSimple (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (r : Fin (m + 1)) :
    let s := Equiv.swap i j
    let q := (b : ℂ) ^ 2
    let a : ℂ := (z i / z j : ℂˣ)
    torusCoordinate b (z ∘ s) r * normalizedSimple q a i j =
      normalizedSimple q a i j * torusCoordinate b z r := by
  let q := (b : ℂ) ^ 2
  let a : ℂ := (z i / z j : ℂˣ)
  let s := Equiv.swap i j
  let R := normalizedSimple q a i j
  let pre := leftWord (m := m) q (prefixWord r.val)
  let post := inverseLeftWord (m := m) q (suffix r.val)
  let C := rotationCoordinates b z
  let C' := rotationCoordinates b (z ∘ s)
  have hL (k : Fin m) : Commute (leftGenerator q k) R :=
    leftSimple_mul_normalizedSimple q a rfl hij
  have hpre : Commute pre R := by
    apply Commute.list_prod_left
    intro T hT
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hT
    exact hL k
  have hpost : Commute post R := by
    apply Commute.list_prod_left
    intro T hT
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hT
    exact ((hL k).sub_left ((Commute.one_left R).smul_left (q - 1))).smul_left q⁻¹
  have hC : C' * R = R * C := rotationCoordinates_mul_normalizedSimple b z hij
  change ((b : ℂ) ^ ((m : ℤ) - 2 * (r.val : ℤ)) • (post * C' * pre)) * R =
    R * ((b : ℂ) ^ ((m : ℤ) - 2 * (r.val : ℤ)) • (post * C * pre))
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 1
  calc
    _ = post * (C' * (pre * R)) := by simp only [mul_assoc]
    _ = post * ((R * C) * pre) := by rw [hpre.eq, ← mul_assoc C', hC]
    _ = _ := by simp only [← mul_assoc, hpost.eq]

end Langlands.BaseChange.CyclicPrincipalSeriesTorusCoordinates

namespace Langlands.BaseChange

open CyclicPrincipalSeriesTorusCoordinates

/-- In the coordinate module the identity vector is an eigenvector of each
torus operator, with the corresponding inducing parameter as eigenvalue. -/
def CyclicPrincipalSeriesTorusCoordinatesStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (i : Fin (m + 1)),
    torusCoordinate b z i (coordinateVector 1) = (z i : ℂ) • coordinateVector 1

theorem cyclicPrincipalSeriesTorusCoordinates : CyclicPrincipalSeriesTorusCoordinatesStatement :=
  fun _ b z i => torusCoordinate_coordinateVector_one b z i

end Langlands.BaseChange
