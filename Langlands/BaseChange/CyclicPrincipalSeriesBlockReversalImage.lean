import Langlands.BaseChange.CyclicPrincipalSeriesWeylImage

/-!
# Weyl image of block reversal

For regular parameters with consecutive ratio \(q\) in each interval,
the image of the interval reversal has the eigenvectors indexed by
permutations that decrease on each interval.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesBlockReversalImage

open CyclicPrincipalSeriesWeylEigenvectors CyclicPrincipalSeriesWeylIntertwiner
open CyclicPrincipalSeriesWeylImage CyclicSteinbergSimpleGenerator
open Langlands.GeneralLinear

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "Z" => Fin (m + 1) → ℂˣ
local notation "EndW" => Module.End ℂ (W → ℂ)

/-- Permutations decreasing on every fiber of a weakly increasing row map. -/
def DecreasesInRows (row : Fin (m + 1) → ℕ) (w : W) : Prop :=
  ∀ ⦃k l⦄, k < l → row k = row l → w l < w k

private theorem swap_lt_swap_of_ne {i j k l : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hkl : k < l) (hne : ¬ (k = i ∧ l = j)) :
    Equiv.swap i j k < Equiv.swap i j l := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega

theorem DecreasesInRows.swap_of_different_rows {row : Fin (m + 1) → ℕ} {w : W}
    (hw : DecreasesInRows row w) {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hrow : row (w⁻¹ i) ≠ row (w⁻¹ j)) :
    DecreasesInRows row (Equiv.swap i j * w) := by
  intro k l hkl hr
  have hne : ¬ (w l = i ∧ w k = j) := by
    rintro ⟨hl, hk⟩
    apply hrow
    simpa only [← hl, ← hk, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using hr.symm
  exact swap_lt_swap_of_ne hij (hw hkl hr) hne

private theorem successive_positions_of_same_row {row : Fin (m + 1) → ℕ} (hmono : Monotone row)
    {w : W} (hw : DecreasesInRows row w) {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hrow : row (w⁻¹ j) = row (w⁻¹ i)) :
    (w⁻¹ i).val = (w⁻¹ j).val + 1 := by
  let x := w⁻¹ j
  let y := w⁻¹ i
  have hlt : i < j := by omega
  have hx : w x = j := by simp [x]
  have hy : w y = i := by simp [y]
  have hxy : x < y := by
    obtain h | h := lt_or_gt_of_ne ((w⁻¹).injective.ne hlt.ne.symm)
    · exact h
    · have hbad := hw h hrow.symm
      rw [hx, hy] at hbad
      exact (hlt.not_gt hbad).elim
  change y.val = x.val + 1
  by_contra hn
  let t : Fin (m + 1) := ⟨x.val + 1, by omega⟩
  have hxt : x < t := by
    change x.val < x.val + 1
    omega
  have hty : t < y := by
    change x.val + 1 < y.val
    omega
  have hrow' : row x = row y := hrow
  have hrt : row t = row x :=
    le_antisymm (by rw [hrow']; exact hmono hty.le) (hmono hxt.le)
  have h1 := hw hxt hrt.symm
  have h2 := hw hty (hrt.trans hrow')
  rw [hx] at h1
  rw [hy] at h2
  omega

private theorem inverse_decreases_in_rows {row : Fin (m + 1) → ℕ} {v : W}
    (hv : DecreasesInRows row v) (hvrow : ∀ i, row (v i) = row i) :
    DecreasesInRows row v⁻¹ := by
  intro x y hxy hrow
  have hinv (i : Fin (m + 1)) : row (v⁻¹ i) = row i := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using (hvrow (v⁻¹ i)).symm
  obtain h | h := lt_or_gt_of_ne ((v⁻¹).injective.ne hxy.ne.symm)
  · exact h
  · have hbad := hv h ((hinv x).trans (hrow.trans (hinv y).symm))
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hbad
    exact (hxy.not_gt hbad).elim

private theorem exists_left_descent_different_rows {row : Fin (m + 1) → ℕ} (hmono : Monotone row)
    {v w : W} (hv : DecreasesInRows row v) (hw : DecreasesInRows row w)
    (hvrow : ∀ i, row (v i) = row i) (hne : w ≠ v) :
    ∃ i j : Fin (m + 1), j.val = i.val + 1 ∧ w⁻¹ j < w⁻¹ i ∧ row (w⁻¹ j) < row (w⁻¹ i) := by
  let u := w * v⁻¹
  have huv : u * v = w := by simp [u, mul_assoc]
  have hnu : u⁻¹ ≠ 1 := by
    intro he
    have h1 : u = 1 := by simpa using congrArg Inv.inv he
    apply hne
    rw [← huv, h1, one_mul]
  have hinv (i : Fin (m + 1)) : row (v⁻¹ i) = row i := by
    simpa only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] using (hvrow (v⁻¹ i)).symm
  have hvr := inverse_decreases_in_rows hv hvrow
  have hu {x y : Fin (m + 1)} (hxy : x < y) (hr : row x = row y) : u x < u y := by
    exact hw (hvr hxy hr) ((hinv y).trans (hr.symm.trans (hinv x).symm))
  obtain ⟨k, hk, hdes⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one hnu
  let i : Fin (m + 1) := ⟨k, by omega⟩
  let j : Fin (m + 1) := ⟨k + 1, hk⟩
  have hij : j.val = i.val + 1 := rfl
  have hlt : i < j := by omega
  have hd : u⁻¹ j < u⁻¹ i := hdes
  have hr : row (u⁻¹ j) < row (u⁻¹ i) := by
    refine lt_of_le_of_ne (hmono hd.le) (fun he => ?_)
    have hbad := hu hd he
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hbad
    exact hlt.not_gt hbad
  have hwrow (x : Fin (m + 1)) : row (w⁻¹ x) = row (u⁻¹ x) := by
    rw [← huv, mul_inv_rev, Equiv.Perm.mul_apply, hinv]
  have hdrow : row (w⁻¹ j) < row (w⁻¹ i) := by simpa only [hwrow] using hr
  have hdw : w⁻¹ j < w⁻¹ i := lt_of_not_ge (fun he => hdrow.not_ge (hmono he))
  exact ⟨i, j, hij, hdw, hdrow⟩

/-- Adjacent ratio \(q\) in each row cuts out the span of the decreasing
indices as the entire coordinate image of row reversal. -/
theorem range_eq_span_decreasing (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (hq : (b : ℂ) ^ 2 ≠ 1) (hq' : (b : ℂ) ^ 2 + 1 ≠ 0)
    (row : Fin (m + 1) → ℕ) (hmono : Monotone row)
    (hwall : ∀ i j, j.val = i.val + 1 → row i = row j →
      (z j : ℂ) = (b : ℂ) ^ 2 * (z i : ℂ))
    (v : W) (hv : DecreasesInRows row v) (hvrow : ∀ i, row (v i) = row i)
    {R : EndW}
    (hR : IsCoordinateIntertwiner b (z ∘ (v⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) v) R) :
    LinearMap.range R = Submodule.span ℂ (weylEigenbasis b z hz hreg '' {w | DecreasesInRows row w}) := by
  apply range_eq_span_of_predecessors b z hz hreg hq hq' v _ hv _ _ hR
  · intro i j hij w hw hd
    apply DecreasesInRows.swap_of_different_rows hw hij
    intro he
    apply hd
    have hsucc := successive_positions_of_same_row hmono hw hij he.symm
    rw [simpleCoefficient, hwall _ _ hsucc he.symm, sub_self, zero_div]
  · intro w hw hne
    obtain ⟨i, j, hij, hdes, hr⟩ := exists_left_descent_different_rows hmono hv hw hvrow hne
    let s := Equiv.swap i j
    let u := s * w
    have hu : DecreasesInRows row u := DecreasesInRows.swap_of_different_rows hw hij hr.ne'
    have hus : s * u = w := by simp [u, s, ← mul_assoc]
    have hlen : permutationInversionCount (m + 1) u + 1 = permutationInversionCount (m + 1) w := by
      rw [← permutationInversionCount_inv u, ← permutationInversionCount_inv w]
      simp only [u, s, mul_inv_rev, Equiv.swap_inv]
      exact permutationInversionCount_mul_simpleReflection hij.symm hdes
    have ha : u⁻¹ i < u⁻¹ j := by
      simpa only [u, s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] using hdes
    refine ⟨i, j, u, hij, hu, hus, by omega, ?_⟩
    exact div_ne_zero (sub_ne_zero.mpr (hreg _ _ ha))
      (sub_ne_zero.mpr (fun he => ha.ne (hz (Units.ext he))))

end Langlands.BaseChange.CyclicPrincipalSeriesBlockReversalImage

namespace Langlands.BaseChange

open CyclicPrincipalSeriesBlockReversalImage CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylIntertwiner Langlands.GeneralLinear

/-- For a regular tuple with consecutive ratio \(q\) in each row, the
coordinate image of interval reversal is the span of the normalized
Weyl vectors whose indices are decreasing in each row. -/
def CyclicPrincipalSeriesBlockReversalImageStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)),
    (b : ℂ) ^ 2 ≠ 1 → (b : ℂ) ^ 2 + 1 ≠ 0 →
    ∀ (row : Fin (m + 1) → ℕ), Monotone row →
    (∀ i j, j.val = i.val + 1 → row i = row j → (z j : ℂ) = (b : ℂ) ^ 2 * (z i : ℂ)) →
    ∀ (v : Equiv.Perm (Fin (m + 1))), DecreasesInRows row v → (∀ i, row (v i) = row i) →
    ∀ R : Module.End ℂ (Equiv.Perm (Fin (m + 1)) → ℂ),
    IsCoordinateIntertwiner b (z ∘ (v⁻¹ : Equiv.Perm (Fin (m + 1)))) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) v) R →
    LinearMap.range R =
      Submodule.span ℂ (weylEigenbasis b z hz hreg '' {w | DecreasesInRows row w})

theorem cyclicPrincipalSeriesBlockReversalImage : CyclicPrincipalSeriesBlockReversalImageStatement := by
  intro m b z hz hreg hq hq' row hmono hwall v hv hvrow R hR
  exact range_eq_span_decreasing b z hz hreg hq hq' row hmono hwall v hv hvrow hR

end Langlands.BaseChange
