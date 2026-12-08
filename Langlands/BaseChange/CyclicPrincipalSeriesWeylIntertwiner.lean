import Langlands.BaseChange.CyclicPrincipalSeriesWeylEigenvectors

/-!
# Weyl intertwining maps in principal-series coordinates

Products of simple rational intertwiners transport the inducing parameters
and preserve the finite and rotation covariance identities and the
normalization by the sign functional.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesWeylIntertwiner

open CyclicFiniteHeckeCommutation CyclicPrincipalSeriesNormalizedSimple
open CyclicRotationIntertwiningCovariance CyclicPrincipalSeriesTorusCoordinates
open CyclicPrincipalSeriesWeylEigenvectors Langlands.GeneralLinear

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "EndW" => Module.End ℂ (W → ℂ)
local notation "Z" => Fin (m + 1) → ℂˣ

/-- The operator identities of a coordinate intertwiner and its prescribed
scalar on the finite sign functional. -/
structure IsCoordinateIntertwiner (b : ℂˣ) (z z' : Z) (c : ℂ) (R : EndW) : Prop where
  finite_commutes : ∀ (i j : Fin (m + 1)), j.val = i.val + 1 →
    Commute (leftSimple ((b : ℂ) ^ 2) i j) R
  rotation_covariant : rotationCoordinates b z' * R = R * rotationCoordinates b z
  torus_covariant : ∀ r, torusCoordinate b z' r * R = R * torusCoordinate b z r
  sign_evaluation : ∀ x, signEvaluation (R x) = c * signEvaluation x

theorem IsCoordinateIntertwiner.one (b : ℂˣ) (z : Z) :
    IsCoordinateIntertwiner b z z 1 1 := by
  constructor
  · intro i j _
    exact Commute.one_right _
  · rw [mul_one, one_mul]
  · intro r
    rw [mul_one, one_mul]
  · intro x
    rw [Module.End.one_apply, one_mul]

theorem IsCoordinateIntertwiner.comp {b : ℂˣ} {z z' z'' : Z}
    {c c' : ℂ} {R S : EndW}
    (hR : IsCoordinateIntertwiner b z' z'' c' R) (hS : IsCoordinateIntertwiner b z z' c S) :
    IsCoordinateIntertwiner b z z'' (c' * c) (R * S) := by
  constructor
  · intro i j hij
    exact (hR.finite_commutes i j hij).mul_right (hS.finite_commutes i j hij)
  · rw [← mul_assoc, hR.rotation_covariant, mul_assoc, hS.rotation_covariant, ← mul_assoc]
  · intro r
    rw [← mul_assoc, hR.torus_covariant, mul_assoc, hS.torus_covariant, ← mul_assoc]
  · intro x
    rw [Module.End.mul_apply, hR.sign_evaluation, hS.sign_evaluation, mul_assoc]

/-- The normalized rational simple operator is a coordinate intertwiner
with sign scalar minus one. -/
theorem isCoordinateIntertwiner_normalizedSimple (b : ℂˣ) (z : Z) {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1)
    (ha : 1 - (b : ℂ) ^ 2 * ((z i / z j : ℂˣ) : ℂ) ≠ 0) :
    IsCoordinateIntertwiner b z (z ∘ Equiv.swap i j) (-1)
      (normalizedSimple ((b : ℂ) ^ 2) (z i / z j : ℂˣ) i j) := by
  have hlt : i < j := by omega
  constructor
  · intro k l hkl
    exact leftSimple_mul_normalizedSimple ((b : ℂ) ^ 2) (z i / z j : ℂˣ) hkl hij
  · exact rotationCoordinates_mul_normalizedSimple b z hij
  · exact torusCoordinate_mul_normalizedSimple b z hij
  · intro x
    rw [signEvaluation_normalizedSimple _ _ ha hlt.ne, neg_one_mul]

private theorem regularOnInversions_rightDescent {b : ℂˣ} {z : Z} {w : W}
    (hreg : RegularOnInversions b z w) {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hw : w j < w i) :
    RegularOnInversions b (z ∘ Equiv.swap i j) (w * Equiv.swap i j) := by
  intro r t hrt ht
  have hpair : ¬ (r = i ∧ t = j) := by
    rintro ⟨rfl, rfl⟩
    exact hw.not_gt (by
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using ht)
  have hst : Equiv.swap i j r < Equiv.swap i j t := by
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.lt_def, Fin.ext_iff] at * <;> omega
  exact hreg _ _ hst ht

/-- The parameters in the source of the Weyl intertwiner are the inversely
permuted target parameters. -/
theorem exists_weylCoordinateIntertwiner (b : ℂˣ) (z : Z) (w : W)
    (hreg : RegularOnInversions b z w) :
    ∃ R : EndW, IsCoordinateIntertwiner b (z ∘ (w⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) w) R := by
  induction w using (measure (permutationInversionCount (m + 1))).wf.induction generalizing z with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      refine ⟨1, ?_⟩
      simpa only [inv_one, Equiv.Perm.coe_one, Function.comp_id, permutationInversionCount_one,
        pow_zero] using IsCoordinateIntertwiner.one b z
    obtain ⟨k, hk, hdesc⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one hw
    let i : Fin (m + 1) := ⟨k, by omega⟩
    let j : Fin (m + 1) := ⟨k + 1, hk⟩
    let s := Equiv.swap i j
    let v := w * s
    let z' := z ∘ s
    let q := (b : ℂ) ^ 2
    let a : ℂ := (z' i / z' j : ℂˣ)
    have hij : j.val = i.val + 1 := rfl
    have hl : i < j := by omega
    have hw' : w j < w i := hdesc
    have hlen : permutationInversionCount (m + 1) v + 1 = permutationInversionCount (m + 1) w :=
      permutationInversionCount_mul_simpleReflection hij.symm hw'
    have hlt : permutationInversionCount (m + 1) v < permutationInversionCount (m + 1) w := by omega
    have ha : 1 - q * a ≠ 0 := by
      intro he
      apply hreg i j hl hw'
      have ha' : a = ((z j / z i : ℂˣ) : ℂ) := by
        simp only [a, z', s, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
      change (z i : ℂ) = q * (z j : ℂ)
      calc
        _ = 1 * (z i : ℂ) := (one_mul _).symm
        _ = _ := by
          rw [sub_eq_zero.mp he, mul_assoc, ha', Units.val_div_eq_div_val,
            div_mul_cancel₀ _ (z i).ne_zero]
    obtain ⟨S, hS⟩ := ih v hlt z' (regularOnInversions_rightDescent hreg hij hw')
    have hR := isCoordinateIntertwiner_normalizedSimple b z' hij ha
    have htarget : z' ∘ s = z := by
      funext r
      simp only [z', s, Function.comp_apply, Equiv.swap_apply_self]
    have hsource : z' ∘ (v⁻¹ : W) = z ∘ (w⁻¹ : W) := by
      funext r
      simp only [z', v, s, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply,
        Equiv.swap_apply_self, Function.comp_apply]
    rw [htarget] at hR
    have hRS := hR.comp hS
    rw [hsource, mul_comm (-1 : ℂ), ← pow_succ, hlen] at hRS
    exact ⟨_, hRS⟩

/-- A Weyl coordinate intertwiner takes the identity coordinate vector to
the normalized joint eigenvector for its Weyl element. -/
theorem IsCoordinateIntertwiner.isWeylEigenvector {b : ℂˣ} {z : Z} {w : W} {R : EndW}
    (h : IsCoordinateIntertwiner b (z ∘ (w⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) w) R) :
    IsWeylEigenvector b z w (R (coordinateVector 1)) := by
  constructor
  · intro r
    have hr := LinearMap.congr_fun (h.torus_covariant r) (coordinateVector 1)
    simp only [Module.End.mul_apply, torusCoordinate_coordinateVector_one, map_smul,
      Function.comp_apply] at hr
    exact hr
  · rw [h.sign_evaluation, signEvaluation_coordinateVector_one, mul_one]

end Langlands.BaseChange.CyclicPrincipalSeriesWeylIntertwiner

namespace Langlands.BaseChange

open CyclicPrincipalSeriesWeylIntertwiner CyclicPrincipalSeriesWeylEigenvectors
open Langlands.GeneralLinear

/-- In regular inversion order the coordinate intertwiner has finite, rotation,
and torus covariance and the Weyl sign on the finite sign functional. -/
def CyclicPrincipalSeriesWeylIntertwinerStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (w : Equiv.Perm (Fin (m + 1))),
    RegularOnInversions b z w →
    ∃ R, IsCoordinateIntertwiner b (z ∘ (w⁻¹ : Equiv.Perm (Fin (m + 1)))) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) w) R

theorem cyclicPrincipalSeriesWeylIntertwiner : CyclicPrincipalSeriesWeylIntertwinerStatement :=
  fun _ b z w hreg => exists_weylCoordinateIntertwiner b z w hreg

end Langlands.BaseChange
