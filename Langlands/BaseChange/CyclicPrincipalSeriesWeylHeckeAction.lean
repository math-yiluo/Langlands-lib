import Langlands.BaseChange.CyclicPrincipalSeriesWeylIntertwiner
import Langlands.BaseChange.CyclicSteinbergSimpleGenerator

/-!
# Simple Hecke action in the sign-normalized Weyl eigenbasis

The finite simple action in the compact evaluation model has the
localized Weyl generator formula after changing to the joint eigenbasis.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesWeylHeckeAction

open CyclicFiniteHeckeCommutation CyclicPrincipalSeriesNormalizedSimple
open CyclicPrincipalSeriesTorusCoordinates CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylIntertwiner CyclicSteinbergSimpleGenerator
open Langlands.GeneralLinear

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "EndW" => Module.End ℂ (W → ℂ)
local notation "Z" => Fin (m + 1) → ℂˣ

private theorem rightSimple_identity (q : ℂ) {i j : Fin (m + 1)} (hij : i < j) :
    rightSimple q i j (coordinateVector 1) = coordinateVector (Equiv.swap i j) := by
  let s := Equiv.swap i j
  have hs : s⁻¹ = s := Equiv.swap_inv _ _
  have hne : s ≠ 1 := by
    intro h
    have he := congrArg (fun w : W => w i) h
    simp only [s, Equiv.swap_apply_left, Equiv.Perm.one_apply] at he
    exact hij.ne he.symm
  funext w
  have he : w * s = 1 ↔ w = s := by rw [mul_eq_one_iff_eq_inv, hs]
  rw [rightSimple_apply]
  change (if w i < w j then q * coordinateVector 1 (w * s)
    else coordinateVector 1 (w * s) + (q - 1) * coordinateVector 1 w) = coordinateVector s w
  simp only [coordinateVector, he]
  by_cases hw : w = s
  · subst w
    have hord : ¬ s i < s j := by
      simpa only [s, Equiv.swap_apply_left, Equiv.swap_apply_right] using hij.not_gt
    simp only [ite_eq_right hord, ite_eq_right hne, ite_true, mul_zero, add_zero]
  · by_cases hw' : w = 1
    · subst w
      simp only [Equiv.Perm.one_apply, ite_eq_left hij, ite_eq_right hw, mul_zero]
    · simp only [ite_eq_right hw, ite_eq_right hw', mul_zero, add_zero, ite_self]

private theorem invert_coordinateVector (v : W) :
    invertCoordinates (coordinateVector v) = coordinateVector v⁻¹ := by
  funext w
  change (if w⁻¹ = v then (1 : ℂ) else 0) = if w = v⁻¹ then 1 else 0
  have h : w⁻¹ = v ↔ w = v⁻¹ := by rw [← inv_inv v, inv_inj, inv_inv]
  simp only [h]

private theorem leftSimple_identity (q : ℂ) {i j : Fin (m + 1)} (hij : i < j) :
    leftSimple q i j (coordinateVector 1) = coordinateVector (Equiv.swap i j) := by
  change invertCoordinates (rightSimple q i j (invertCoordinates (coordinateVector 1))) = _
  rw [invert_coordinateVector, inv_one, rightSimple_identity q hij, invert_coordinateVector,
    Equiv.swap_inv]

private theorem scaled_normalizedSimple_identity (q a : ℂ) {i j : Fin (m + 1)}
    (hij : i < j) (ha : 1 - q * a ≠ 0) :
    (1 - q * a) • normalizedSimple q a i j (coordinateVector 1) =
      (1 - a) • coordinateVector (Equiv.swap i j) + ((q - 1) * a) • coordinateVector 1 := by
  rw [normalizedSimple, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ ha, one_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
    rightSimple_identity q hij]

private theorem inversionCount_leftSwap_descent {w : W} {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1) (hw : w⁻¹ j < w⁻¹ i) :
    permutationInversionCount (m + 1) (Equiv.swap i j * w) + 1 =
      permutationInversionCount (m + 1) w := by
  rw [← permutationInversionCount_inv (Equiv.swap i j * w), mul_inv_rev, Equiv.swap_inv,
    ← simpleReflection, permutationInversionCount_mul_simpleReflection hij.symm hw,
    permutationInversionCount_inv]

private theorem sign_leftSwap (w : W) {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    (-1 : ℂ) ^ permutationInversionCount (m + 1) w * (-1) =
      (-1 : ℂ) ^ permutationInversionCount (m + 1) (Equiv.swap i j * w) := by
  have hlt : i < j := by omega
  let s := Equiv.swap i j
  change _ = (-1 : ℂ) ^ permutationInversionCount (m + 1) (s * w)
  obtain hw | hw := lt_or_gt_of_ne ((w⁻¹ : W).injective.ne hlt.ne)
  · have hd : (s * w)⁻¹ j < (s * w)⁻¹ i := by
      simpa only [s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right] using hw
    have hlen := inversionCount_leftSwap_descent hij hd
    change permutationInversionCount (m + 1) (s * (s * w)) + 1 = _ at hlen
    rw [← mul_assoc, show s * s = 1 from Equiv.swap_mul_self _ _, one_mul] at hlen
    rw [← hlen, pow_succ]
  · have hlen := inversionCount_leftSwap_descent hij hw
    change permutationInversionCount (m + 1) (s * w) + 1 = _ at hlen
    rw [← hlen, pow_succ]
    ring

private theorem mul_inverse_source (z : Z) (w : W) (i j : Fin (m + 1)) :
    (z ∘ (w⁻¹ : W)) ∘ Equiv.swap i j = z ∘ ((Equiv.swap i j * w)⁻¹ : W) := by
  funext r
  simp only [Function.comp_apply, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]

private theorem intertwiner_identity_eq_basis (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    {w : W} {R : EndW}
    (hR : IsCoordinateIntertwiner b (z ∘ (w⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) w) R) :
    R (coordinateVector 1) = weylEigenbasis b z hz hreg w :=
  eq_weylEigenbasis_of_isWeylEigenvector b z hz hreg hR.isWeylEigenvector

private theorem leftSimple_normalizedSimple_wall (q : ℂ) (hq : q ≠ 1) (hq' : q + 1 ≠ 0)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    leftSimple q i j (normalizedSimple q q i j (coordinateVector 1)) =
      -(normalizedSimple q q i j (coordinateVector 1)) := by
  have hlt : i < j := by omega
  let R := normalizedSimple q q i j
  have hcomm : Commute (rightSimple q i j) R := by
    unfold R normalizedSimple
    exact (((Commute.refl _).smul_right (1 - q)).add_right
      ((Commute.one_right _).smul_right ((q - 1) * q))).smul_right (1 - q * q)⁻¹
  have hsign : rightSimple q i j (R (coordinateVector 1)) = -(R (coordinateVector 1)) :=
    (mem_range_normalizedSimple_at_wall q hq hq' hlt.ne _).mp ⟨coordinateVector 1, rfl⟩
  have hl := LinearMap.congr_fun (leftSimple_mul_normalizedSimple q q hij hij) (coordinateVector 1)
  have hr := LinearMap.congr_fun hcomm.eq (coordinateVector 1)
  simp only [Module.End.mul_apply, leftSimple_identity q hlt] at hl
  simp only [Module.End.mul_apply, rightSimple_identity q hlt] at hr
  exact hl.trans (hr.symm.trans hsign)

private theorem leftSimple_basis_relation (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (hq : (b : ℂ) ^ 2 ≠ 1) (hq' : (b : ℂ) ^ 2 + 1 ≠ 0)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (w : W) :
    let s := Equiv.swap i j
    let a : ℂ := (z (w⁻¹ j) / z (w⁻¹ i) : ℂˣ)
    let q := (b : ℂ) ^ 2
    let e := weylEigenbasis b z hz hreg
    (1 - a) • leftSimple q i j (e w) + ((q - 1) * a) • e w =
      (1 - q * a) • e (s * w) := by
  let e := weylEigenbasis b z hz hreg
  let s := Equiv.swap i j
  let q := (b : ℂ) ^ 2
  let z₀ := z ∘ (w⁻¹ : W)
  let a : ℂ := (z₀ j / z₀ i : ℂˣ)
  have hlt : i < j := by omega
  have hsrc : z₀ ∘ s = z ∘ ((s * w)⁻¹ : W) := mul_inverse_source z w i j
  change (1 - a) • leftSimple q i j (e w) + ((q - 1) * a) • e w =
    (1 - q * a) • e (s * w)
  by_cases ha : 1 - q * a ≠ 0
  · obtain ⟨F, hF⟩ := exists_weylCoordinateIntertwiner b z w (fun k l hkl _ => hreg k l hkl)
    let R := normalizedSimple q a i j
    have ha' : (( (z₀ ∘ s) i / (z₀ ∘ s) j : ℂˣ) : ℂ) = a := by
      simp only [a, s, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hh : 1 - q * (((z₀ ∘ s) i / (z₀ ∘ s) j : ℂˣ) : ℂ) ≠ 0 := ha' ▸ ha
    have hR := isCoordinateIntertwiner_normalizedSimple b (z₀ ∘ s) hij hh
    have hs' : (z₀ ∘ s) ∘ s = z₀ := by
      funext r
      simp only [s, Function.comp_apply, Equiv.swap_apply_self]
    change IsCoordinateIntertwiner b (z₀ ∘ s) ((z₀ ∘ s) ∘ s) (-1)
      (normalizedSimple q (((z₀ ∘ s) i / (z₀ ∘ s) j : ℂˣ) : ℂ) i j) at hR
    rw [hs', ha'] at hR
    have hFR := hF.comp hR
    rw [hsrc, sign_leftSwap w hij] at hFR
    have he₁ : F (coordinateVector 1) = e w := intertwiner_identity_eq_basis b z hz hreg hF
    have he₂ : F (R (coordinateVector 1)) = e (s * w) :=
      intertwiner_identity_eq_basis b z hz hreg hFR
    have hd := LinearMap.congr_fun (hF.finite_commutes i j hij).eq (coordinateVector 1)
    simp only [Module.End.mul_apply, he₁] at hd
    change leftSimple q i j (e w) = F (leftSimple q i j (coordinateVector 1)) at hd
    rw [leftSimple_identity q hlt] at hd
    have h := congrArg (fun x => F x) (scaled_normalizedSimple_identity q a hlt ha)
    change F ((1 - q * a) • R (coordinateVector 1)) =
      F ((1 - a) • coordinateVector s + ((q - 1) * a) • coordinateVector 1) at h
    rw [map_smul, map_add, map_smul, map_smul, he₁, he₂, ← hd] at h
    exact h.symm
  · have hzero : 1 - q * a = 0 := not_ne_iff.mp ha
    have hab : (z₀ i : ℂ) = q * (z₀ j : ℂ) := by
      calc
        _ = 1 * (z₀ i : ℂ) := (one_mul _).symm
        _ = _ := by
          rw [sub_eq_zero.mp hzero, mul_assoc]
          change q * (((z₀ j / z₀ i : ℂˣ) : ℂ) * (z₀ i : ℂ)) = _
          rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ (z₀ i).ne_zero]
    have hw : w⁻¹ j < w⁻¹ i := by
      have hnot : ¬ w⁻¹ i < w⁻¹ j := fun h => hreg _ _ h hab
      exact lt_of_le_of_ne (le_of_not_gt hnot) ((w⁻¹ : W).injective.ne hlt.ne.symm)
    let v := s * w
    obtain ⟨F, hF⟩ := exists_weylCoordinateIntertwiner b z v (fun k l hkl _ => hreg k l hkl)
    have ha' : ((z₀ i / z₀ j : ℂˣ) : ℂ) = q := by
      rw [Units.val_div_eq_div_val, hab, mul_div_cancel_right₀ _ (z₀ j).ne_zero]
    have hh : 1 - q * (((z₀ i / z₀ j : ℂˣ) : ℂ)) ≠ 0 := by
      rw [ha', show 1 - q * q = (1 - q) * (q + 1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hq.symm) hq'
    have hR := isCoordinateIntertwiner_normalizedSimple b z₀ hij hh
    change IsCoordinateIntertwiner b z₀ (z₀ ∘ s) (-1)
      (normalizedSimple q ((z₀ i / z₀ j : ℂˣ) : ℂ) i j) at hR
    rw [hsrc, ha'] at hR
    have hFR := hF.comp hR
    have hl := inversionCount_leftSwap_descent hij hw
    change permutationInversionCount (m + 1) v + 1 =
      permutationInversionCount (m + 1) w at hl
    rw [← pow_succ, hl] at hFR
    let R := normalizedSimple q q i j
    have hew : F (R (coordinateVector 1)) = e w :=
      intertwiner_identity_eq_basis b z hz hreg hFR
    have hL : leftSimple q i j (e w) = -e w := by
      have h := LinearMap.congr_fun (hF.finite_commutes i j hij).eq (R (coordinateVector 1))
      simp only [Module.End.mul_apply, hew] at h
      change leftSimple q i j (e w) = _
      rw [h]
      change F (leftSimple q i j (normalizedSimple q q i j (coordinateVector 1))) = _
      rw [leftSimple_normalizedSimple_wall q hq hq' hij, map_neg, hew]
    rw [hL, hzero, zero_smul, smul_neg, ← neg_smul, ← add_smul,
      show -(1 - a) + (q - 1) * a = -(1 - q * a) by ring, hzero, neg_zero, zero_smul]

/-- In the joint eigenbasis the left simple generator is `(1+S)D-1`,
with diagonal coefficient `(z_{w⁻¹ i}-q z_{w⁻¹ j})/(z_{w⁻¹ i}-z_{w⁻¹ j})`. -/
theorem leftSimple_weylEigenbasis (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (hq : (b : ℂ) ^ 2 ≠ 1) (hq' : (b : ℂ) ^ 2 + 1 ≠ 0)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) (w : W) :
    let s := Equiv.swap i j
    let q := (b : ℂ) ^ 2
    let d := simpleCoefficient q (fun k => (z k : ℂ)) i j w
    let e := weylEigenbasis b z hz hreg
    leftSimple q i j (e w) = d • e (s * w) + (d - 1) • e w := by
  let q := (b : ℂ) ^ 2
  let s := Equiv.swap i j
  let d := simpleCoefficient q (fun k => (z k : ℂ)) i j w
  let e := weylEigenbasis b z hz hreg
  let u := z (w⁻¹ i)
  let v := z (w⁻¹ j)
  let a : ℂ := (v / u : ℂˣ)
  have ha : a * (u : ℂ) = (v : ℂ) := by
    change ((v / u : ℂˣ) : ℂ) * (u : ℂ) = _
    rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ u.ne_zero]
  have hlt : i < j := by omega
  have hu : (u : ℂ) ≠ (v : ℂ) :=
    fun he => hlt.ne (w⁻¹.injective (hz (Units.ext he)))
  have ha₁ : 1 - a ≠ 0 := by
    intro he
    apply hu
    rwa [← sub_eq_zero.mp he, one_mul] at ha
  have hd : d = (1 - q * a) / (1 - a) := by
    have hnum : (1 - q * a) * (u : ℂ) = (u : ℂ) - q * (v : ℂ) := by
      rw [sub_mul, one_mul, mul_assoc, ha]
    have hden : (1 - a) * (u : ℂ) = (u : ℂ) - (v : ℂ) := by rw [sub_mul, one_mul, ha]
    change ((u : ℂ) - q * (v : ℂ)) / ((u : ℂ) - (v : ℂ)) = _
    rw [← hnum, ← hden, mul_div_mul_right _ _ u.ne_zero]
  have hc : (1 - a) • leftSimple q i j (e w) =
      (1 - q * a) • e (s * w) - ((q - 1) * a) • e w :=
    eq_sub_iff_add_eq.mpr (leftSimple_basis_relation b z hz hreg hq hq' hij w)
  have hd₁ : (1 - a)⁻¹ * (1 - q * a) = d := by rw [hd, div_eq_mul_inv, mul_comm]
  have hd₂ : (1 - a)⁻¹ * ((q - 1) * a) = 1 - d := by
    apply (eq_sub_iff_add_eq).2
    rw [hd, div_eq_mul_inv, mul_comm (1 - q * a), ← mul_add,
      show (q - 1) * a + (1 - q * a) = 1 - a by ring, inv_mul_cancel₀ ha₁]
  change leftSimple q i j (e w) = _
  calc
    _ = (1 - a)⁻¹ • ((1 - a) • leftSimple q i j (e w)) := by
      rw [smul_smul, inv_mul_cancel₀ ha₁, one_smul]
    _ = _ := by rw [hc, smul_sub, smul_smul, smul_smul, hd₁, hd₂, sub_eq_add_neg, ← neg_smul, neg_sub]

/-- The matrix of the finite left simple action is Waldspurger's specialized
simple generator in the sign-normalized Weyl eigenbasis. -/
theorem toMatrix_leftSimple_weylEigenbasis (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (hq : (b : ℂ) ^ 2 ≠ 1) (hq' : (b : ℂ) ^ 2 + 1 ≠ 0)
    {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    let e := weylEigenbasis b z hz hreg
    LinearMap.toMatrix e e (leftSimple ((b : ℂ) ^ 2) i j) =
      simpleGenerator ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j := by
  let e := weylEigenbasis b z hz hreg
  let d := simpleCoefficient ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j
  let s := Equiv.swap i j
  change LinearMap.toMatrix e e _ = (1 + swapMatrix i j) * Matrix.diagonal d - 1
  ext p w
  rw [LinearMap.toMatrix_apply, leftSimple_weylEigenbasis b z hz hreg hq hq' hij w,
    Matrix.sub_apply, Matrix.mul_diagonal, Matrix.add_apply]
  have he : s * p = w ↔ s * w = p := by
    constructor <;> intro h <;> rw [← h, Equiv.swap_mul_self_mul]
  change e.repr (d w • e (s * w) + (d w - 1) • e w) p =
    ((1 : Matrix W W ℂ) p w + swapMatrix i j p w) * d w - (1 : Matrix W W ℂ) p w
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Module.Basis.repr_self,
    smul_eq_mul, Finsupp.single_apply, Matrix.one_apply, swapMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  change _ = ((if p = w then 1 else 0) + (if s * p = w then 1 else 0)) * d w -
    (if p = w then 1 else 0)
  simp only [he]
  by_cases hp : p = w
  · subst p
    split_ifs <;> ring
  · have hp' : w ≠ p := fun h => hp h.symm
    simp only [ite_eq_right hp, ite_eq_right hp']
    split_ifs <;> ring

end Langlands.BaseChange.CyclicPrincipalSeriesWeylHeckeAction

namespace Langlands.BaseChange

open CyclicFiniteHeckeCommutation CyclicPrincipalSeriesWeylEigenvectors
open CyclicPrincipalSeriesWeylHeckeAction CyclicSteinbergSimpleGenerator

/-- In the regular specialized Weyl eigenbasis the finite simple operators
have the localized generator matrices. -/
def CyclicPrincipalSeriesWeylHeckeActionStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (hz : Function.Injective z)
    (hreg : ∀ i j : Fin (m + 1), i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ)),
    (b : ℂ) ^ 2 ≠ 1 → (b : ℂ) ^ 2 + 1 ≠ 0 →
    ∀ {i j : Fin (m + 1)}, j.val = i.val + 1 →
    let e := weylEigenbasis b z hz hreg
    LinearMap.toMatrix e e (leftSimple ((b : ℂ) ^ 2) i j) =
      simpleGenerator ((b : ℂ) ^ 2) (fun k => (z k : ℂ)) i j

theorem cyclicPrincipalSeriesWeylHeckeAction : CyclicPrincipalSeriesWeylHeckeActionStatement :=
  fun _ b z hz hreg hq hq' _ _ hij => toMatrix_leftSimple_weylEigenbasis b z hz hreg hq hq' hij

end Langlands.BaseChange
