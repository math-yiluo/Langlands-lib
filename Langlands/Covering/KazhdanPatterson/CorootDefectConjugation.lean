import Langlands.Covering.KazhdanPatterson.CorootConcatenation

/-! # Transport of the coroot defect by monomial conjugation -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {m : ℕ} {F W A : Type*} [Field F] [Group W] [CommGroup A]
  {q : W →* SpecialLinearGroup (Fin (m + 1)) F} (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

/-- The two-parameter multiplicative defect of the canonical coroot lift. -/
noncomputable def rootCorootPowerDefect {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ) : q.ker :=
  ⟨rootCorootPowerLift e hq hij x * rootCorootPowerLift e hq hij y *
      (rootCorootPowerLift e hq hij (x * y))⁻¹, by
    apply MonoidHom.mem_ker.mpr
    apply toGL_injective
    simp only [map_mul, map_inv, map_one, toGL_rootCorootPowerLift e hq he hc hk]
    rw [← map_inv, ← map_mul, ← map_mul, ← map_one diagonalUnits]
    congr 1
    funext k
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · simp [hkj, hij.symm, mul_inv_rev, mul_comm]
        rw [← mul_inv_rev, mul_comm y x, mul_inv_cancel]
      · simp [hki, hkj]⟩

include hc hk in
/-- A monomial lift sends a coroot word to the ratio of the scaled coroot words. -/
theorem monomial_conj_rootCorootPowerLift (g : W) (w : Equiv.Perm (Fin (m + 1))) (d : Fin (m + 1) → Fˣ)
    (hg : toGL (q g) = monomialRepresentative w d) {i j : Fin (m + 1)} (hij : i ≠ j) (t : Fˣ) :
    g * rootCorootPowerLift e hq hij t * g⁻¹ =
      rootCorootPowerLift e hq (w.injective.ne hij) (d i / d j * t) *
        (rootCorootPowerLift e hq (w.injective.ne hij) (d i / d j))⁻¹ := by
  let u := rootWeylPowerLift e hq i j hij
  let v := rootWeylPowerLift e hq (w i) (w j) (w.injective.ne hij)
  have hw (x : Fˣ) : g * u x * g⁻¹ = v (d i / d j * x) :=
    monomial_conj_rootWeylPowerLift e hq hc hk g w d hg i j hij x
  change g * (u t * (u 1)⁻¹) * g⁻¹ = (v (d i / d j * t) * (v 1)⁻¹) *
    (v (d i / d j) * (v 1)⁻¹)⁻¹
  calc
    _ = (g * u t * g⁻¹) * (g * u 1 * g⁻¹)⁻¹ := by group
    _ = _ := by rw [hw, hw, mul_one]; group

private theorem perm_exists_two_coordinates {i j a b : Fin m} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ w : Equiv.Perm (Fin m), w i = a ∧ w j = b := by
  let u := Equiv.swap i a
  have hui : u i = a := Equiv.swap_apply_left _ _
  have hja : u j ≠ a := hui ▸ u.injective.ne hij.symm
  let v := Equiv.swap (u j) b
  refine ⟨v * u, ?_, Equiv.swap_apply_left _ _⟩
  change v (u i) = a
  rw [hui]
  exact Equiv.swap_apply_of_ne_of_ne hja.symm hab

variable (ιA : A →* W) (hιA : ∀ t : A, ιA t ∈ Subgroup.center W) (B : Fˣ →* Fˣ →* A)

private theorem coroot_ratio_of_bilinear {i j : Fin (m + 1)} (hij : i ≠ j)
    (hB : ∀ x y, (rootCorootPowerDefect e hq he hc hk hij x y).val = ιA (B x y)) (a t : Fˣ) :
    rootCorootPowerLift e hq hij (a * t) * (rootCorootPowerLift e hq hij a)⁻¹ =
      ιA ((B t a)⁻¹) * rootCorootPowerLift e hq hij t := by
  let u := rootCorootPowerLift e hq hij
  have hr : u t * u a * (u (t * a))⁻¹ = ιA (B t a) := hB t a
  rw [map_inv, ← hr, mul_comm a t]
  change u (t * a) * (u a)⁻¹ = (u t * u a * (u (t * a))⁻¹)⁻¹ * u t
  group

include hιA in
/-- A bilinear central defect at one root determines the canonical defect at every root. -/
theorem rootCorootPowerDefect_eq_of_bilinear {a b : Fin (m + 1)} (hab : a ≠ b)
    (hB : ∀ x y, (rootCorootPowerDefect e hq he hc hk hab x y).val = ιA (B x y))
    {i j : Fin (m + 1)} (hij : i ≠ j) (x y : Fˣ) :
    (rootCorootPowerDefect e hq he hc hk hij x y).val = ιA (B x y) := by
  obtain ⟨w, hwi, hwj⟩ := perm_exists_two_coordinates hij hab
  subst a
  subst b
  obtain ⟨d, hd⟩ := weylMatrix_monomial (F := F) w
  obtain ⟨g, hg⟩ := hq (weylMatrix w)
  have hgd : toGL (q g) = monomialRepresentative w d := hg ▸ hd
  let u := rootCorootPowerLift e hq hij
  let v := rootCorootPowerLift e hq hab
  let scale := d i / d j
  let z (t : Fˣ) := ιA ((B t scale)⁻¹)
  have hz (t : Fˣ) : z t ∈ Subgroup.center W := hιA _
  have hconj (t : Fˣ) : g * u t * g⁻¹ = z t * v t := by
    have hh := monomial_conj_rootCorootPowerLift e hq hc hk g w d hgd hij t
    exact hh.trans (coroot_ratio_of_bilinear e hq he hc hk ιA B hab hB scale t)
  have hzm : z x * z y = z (x * y) := by
    change ιA ((B x scale)⁻¹) * ιA ((B y scale)⁻¹) = ιA ((B (x * y) scale)⁻¹)
    rw [← map_mul, map_mul B, MonoidHom.mul_apply, mul_inv_rev, mul_comm]
  let k := rootCorootPowerDefect e hq he hc hk hij x y
  have hcentral : g * k.val * g⁻¹ = k.val := by
    rw [Subgroup.mem_center_iff.mp (hc k.property) g, mul_inv_cancel_right]
  change k.val = _
  calc
    _ = g * k.val * g⁻¹ := hcentral.symm
    _ = (g * u x * g⁻¹) * (g * u y * g⁻¹) * (g * u (x * y) * g⁻¹)⁻¹ := by
      change g * (u x * u y * (u (x * y))⁻¹) * g⁻¹ = _
      group
    _ = (z (x * y) * (v x * v y * (v (x * y))⁻¹)) * (z (x * y))⁻¹ := by
      rw [hconj, hconj, hconj, mul_inv_rev, ← hzm]
      rw [show z x * v x * (z y * v y) = (z x * z y) * (v x * v y) from by
        simp only [mul_assoc]
        rw [← mul_assoc (v x), Subgroup.mem_center_iff.mp (hz y) (v x), mul_assoc]]
      group
    _ = _ := by
      rw [Subgroup.mem_center_iff.mp (hz (x * y)) _ |>.symm, mul_inv_cancel_right]
      exact hB x y

end Langlands.KazhdanPatterson
