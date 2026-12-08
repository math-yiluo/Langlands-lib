import Langlands.BaseChange.CyclicPrincipalSeriesWeylIntertwiner

/-!
# Weyl coordinates for a uniform shift of the inducing parameters

For pairwise distinct nonzero parameters `z` satisfying `z i ≠ q * z j`
for `i < j`, where `q = b ^ 2`, suppose inverse permutation scales each by `ζ`.
Then
the normalized Weyl intertwiner permutes the sign-normalized eigenbasis
by right multiplication. The source and target use the same compact
evaluation coordinates.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicPrincipalSeriesRowTwist

open CyclicRotationIntertwiningCovariance CyclicPrincipalSeriesTorusCoordinates
open CyclicPrincipalSeriesWeylEigenvectors CyclicPrincipalSeriesWeylIntertwiner
open Langlands.GeneralLinear

variable {m : ℕ}

local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "EndW" => Module.End ℂ (W → ℂ)
local notation "Z" => Fin (m + 1) → ℂˣ

private theorem inversionCount_sign (w : W) :
    (-1 : ℂ) ^ permutationInversionCount (m + 1) w =
      (((Equiv.Perm.sign w : ℤˣ) : ℤ) : ℂ) := by
  induction w using (measure (permutationInversionCount (m + 1))).wf.induction with
  | h w ih =>
    by_cases hw : w = 1
    · simp [hw, permutationInversionCount_one]
    obtain ⟨k, hk, hdesc⟩ := Langlands.SegmentFullJacquet.exists_descent_of_ne_one hw
    let i : Fin (m + 1) := ⟨k, by omega⟩
    let j : Fin (m + 1) := ⟨k + 1, hk⟩
    let s := Equiv.swap i j
    let v := w * s
    have hne : i ≠ j := by
      intro he
      have h := congrArg Fin.val he
      change k = k + 1 at h
      omega
    have hlen : permutationInversionCount (m + 1) v + 1 =
        permutationInversionCount (m + 1) w :=
      permutationInversionCount_mul_simpleReflection (show i.val + 1 = j.val from rfl) hdesc
    have hv : permutationInversionCount (m + 1) v < permutationInversionCount (m + 1) w := by
      omega
    have hvs : v * s = w := by simp [v, s, mul_assoc]
    calc
      _ = (-1 : ℂ) ^ permutationInversionCount (m + 1) v * (-1) := by rw [← hlen, pow_succ]
      _ = (((Equiv.Perm.sign (v * s) : ℤˣ) : ℤ) : ℂ) := by
        rw [ih v hv]
        simp [Equiv.Perm.sign_mul, s, Equiv.Perm.sign_swap hne]
      _ = _ := by rw [hvs]

private theorem signPower_mul (u v : W) :
    (-1 : ℂ) ^ permutationInversionCount (m + 1) (u * v) =
      (-1 : ℂ) ^ permutationInversionCount (m + 1) u *
        (-1 : ℂ) ^ permutationInversionCount (m + 1) v := by
  simp [inversionCount_sign, Equiv.Perm.sign_mul]

/-- Uniform scaling of the parameters scales the rotation operator by the
same scalar. -/
theorem rotationCoordinates_of_scale (b : ℂˣ) {z z' : Z} {ζ : ℂ}
    (hscale : ∀ i, (z' i : ℂ) = ζ * (z i : ℂ)) :
    rotationCoordinates b z' = ζ • rotationCoordinates b z := by
  apply LinearMap.ext
  intro x
  funext w
  simp only [rotationCoordinates_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
    CyclicRotationIntertwiningCovariance.rotationWeight, hscale]
  ring

/-- The torus words have the same uniform scaling law. -/
theorem torusCoordinate_of_scale (b : ℂˣ) {z z' : Z} {ζ : ℂ}
    (hscale : ∀ i, (z' i : ℂ) = ζ * (z i : ℂ)) (i : Fin (m + 1)) :
    torusCoordinate b z' i = ζ • torusCoordinate b z i := by
  unfold torusCoordinate
  rw [rotationCoordinates_of_scale b hscale, mul_smul_comm, smul_mul_assoc, smul_comm]

/-- The Weyl intertwiner for a uniform parameter shift acts in the fixed
coordinate space by the corresponding right permutation of the eigenbasis. -/
theorem apply_weylEigenbasis (b : ℂˣ) (z : Z)
    (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (a : W) {ζ : ℂ} (hscale : ∀ i, (z (a⁻¹ i) : ℂ) = ζ * (z i : ℂ))
    {R : EndW}
    (hR : IsCoordinateIntertwiner b (z ∘ (a⁻¹ : W)) z
      ((-1 : ℂ) ^ permutationInversionCount (m + 1) a) R)
    (w : W) :
    R (weylEigenbasis b z hz hreg w) = weylEigenbasis b z hz hreg (w * a) := by
  apply eq_weylEigenbasis_of_isWeylEigenvector
  have he := weylEigenbasis_spec b z hz hreg w
  constructor
  · intro r
    have hX := congrArg (fun T : EndW => T (weylEigenbasis b z hz hreg w)) (hR.torus_covariant r)
    simp only [Module.End.mul_apply] at hX
    rw [torusCoordinate_of_scale b (z' := z ∘ (a⁻¹ : W)) hscale, LinearMap.smul_apply,
      he.1 r, map_smul, map_smul, smul_smul] at hX
    simpa only [mul_inv_rev, Equiv.Perm.mul_apply, hscale] using hX
  · rw [hR.sign_evaluation, he.2, signPower_mul, mul_comm]

/-- On the common coordinate space the Weyl intertwiner satisfies the
rotation covariance for the uniform determinant twist. -/
theorem rotation_mul_shift (b : ℂˣ) (z : Z) (a : W) {ζ c : ℂ}
    (hscale : ∀ i, (z (a⁻¹ i) : ℂ) = ζ * (z i : ℂ)) {R : EndW}
    (hR : IsCoordinateIntertwiner b (z ∘ (a⁻¹ : W)) z c R) :
    rotationCoordinates b z * R = ζ • (R * rotationCoordinates b z) := by
  rw [hR.rotation_covariant, rotationCoordinates_of_scale b (z' := z ∘ (a⁻¹ : W)) hscale,
    mul_smul_comm]

end Langlands.BaseChange.CyclicPrincipalSeriesRowTwist

namespace Langlands.BaseChange

open CyclicPrincipalSeriesWeylEigenvectors CyclicPrincipalSeriesWeylIntertwiner
open Langlands.GeneralLinear

/-- A uniform inverse permutation of the regular parameters admits a
normalized Weyl intertwiner acting by the corresponding right shift. -/
def CyclicPrincipalSeriesRowTwistStatement : Prop :=
  ∀ (m : ℕ) (b : ℂˣ) (z : Fin (m + 1) → ℂˣ) (hz : Function.Injective z)
    (hreg : ∀ i j, i < j → (z i : ℂ) ≠ (b : ℂ) ^ 2 * (z j : ℂ))
    (a : Equiv.Perm (Fin (m + 1))) (ζ : ℂ),
    (∀ i, (z (a⁻¹ i) : ℂ) = ζ * (z i : ℂ)) →
    ∃ R : Module.End ℂ (Equiv.Perm (Fin (m + 1)) → ℂ),
      IsCoordinateIntertwiner b (z ∘ (a⁻¹ : Equiv.Perm (Fin (m + 1)))) z
        ((-1 : ℂ) ^ permutationInversionCount (m + 1) a) R ∧
      ∀ w, R (weylEigenbasis b z hz hreg w) = weylEigenbasis b z hz hreg (w * a)

theorem cyclicPrincipalSeriesRowTwist : CyclicPrincipalSeriesRowTwistStatement := by
  intro m b z hz hreg a ζ hscale
  obtain ⟨R, hR⟩ := exists_weylCoordinateIntertwiner b z a fun i j hij _ => hreg i j hij
  exact ⟨R, hR, CyclicPrincipalSeriesRowTwist.apply_weylEigenbasis b z hz hreg a hscale hR⟩

end Langlands.BaseChange
