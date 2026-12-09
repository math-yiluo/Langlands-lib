import Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacterWeylTwist

/-! # Root powers in covers whose cocycle is the torus pairing on the diagonal -/

namespace Langlands.KazhdanPatterson

open scoped commutatorElement
open NormalizedTwoCocycle.Extension (inl sectionMap)

attribute [local instance] trivialCoefficientAction

section Generic

variable {G U A : Type*} [Group G] [CommGroup U] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle G A) (d : (Fin r → U) →* G) (H : U →* U →* A) (c : ℤ)
  (hσ : ∀ t s, σ (d t, d s) = torusPairing H c t s)

include hσ in
/-- Powers of an element over the diagonal: the coefficient is the `k`-th power of the
coefficient times the self-pairing to the power `k choose 2`. -/
theorem kpDiagonalCover_pow {x : σ.Extension} {t : Fin r → U} (hx : x.right = d t) (k : ℕ) :
    x ^ k = inl σ (x.left ^ k * torusPairing H c t t ^ k.choose 2) * sectionMap σ (d (t ^ k)) := by
  have hl : (x ^ k).left = x.left ^ k * torusPairing H c t t ^ k.choose 2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hrk : (x ^ k).right = d (t ^ k) := by
        change NormalizedTwoCocycle.Extension.projection σ (x ^ k) = _
        rw [map_pow, NormalizedTwoCocycle.Extension.projection_apply, hx, map_pow]
      rw [pow_succ x, NormalizedTwoCocycle.Extension.mul_left, ih, hrk, hx, hσ]
      change x.left ^ k * torusPairing H c t t ^ k.choose 2 * x.left *
          torusPairing H c (t ^ k) t = _
      rw [map_pow (torusPairing H c) t k, MonoidHom.pow_apply, Nat.choose_succ_succ,
        Nat.choose_one_right, pow_succ, pow_add]
      ac_rfl
  have hr : (x ^ k).right = d (t ^ k) := by
    change NormalizedTwoCocycle.Extension.projection σ (x ^ k) = _
    rw [map_pow, NormalizedTwoCocycle.Extension.projection_apply, hx, map_pow]
  rw [← hl, ← hr, NormalizedTwoCocycle.Extension.inl_mul_sectionMap]

include hσ in
/-- The commutator of two elements over the diagonal is the torus commutator pairing of their
projections. -/
theorem kpDiagonalCover_commutatorElement {x y : σ.Extension} {t s : Fin r → U}
    (hx : x.right = d t) (hy : y.right = d s) :
    ⁅x, y⁆ = inl σ (torusCommutatorPairing H c t s) := by
  let b := torusCommutatorPairing H c t s
  have hxy : x * y = inl σ b * (y * x) := by
    apply NormalizedTwoCocycle.Extension.ext
    · simp only [NormalizedTwoCocycle.Extension.mul_left,
        NormalizedTwoCocycle.Extension.inl_left, NormalizedTwoCocycle.Extension.inl_right,
        NormalizedTwoCocycle.Extension.mul_right, NormalizedTwoCocycle.one_left, mul_one]
      rw [hx, hy, hσ, hσ]
      change x.left * y.left * torusPairing H c t s =
        b * (y.left * x.left * torusPairing H c s t)
      calc
        _ = (b * torusPairing H c s t) * (y.left * x.left) := by
          change _ = (torusCommutatorPairing H c t s * torusPairing H c s t) * (y.left * x.left)
          rw [torusCommutatorPairing_apply, div_mul_cancel]
          ac_rfl
        _ = _ := by ac_rfl
    · simp only [NormalizedTwoCocycle.Extension.mul_right,
        NormalizedTwoCocycle.Extension.inl_right, one_mul, hx, hy, ← map_mul, mul_comm t s]
  calc
    ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by rw [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = inl σ b := by rw [hxy, mul_inv_cancel_right]

include hσ in
/-- The root power element `x ^ n * ⁅x, y⁆ ^ (n choose 2)` over the diagonal, when the
coefficients are killed by `n`. -/
theorem kpDiagonalCover_rootPower {n : ℕ} (hA : ∀ a : A, a ^ n = 1) {x y : σ.Extension}
    {t s : Fin r → U} (hx : x.right = d t) (hy : y.right = d s) :
    x ^ n * ⁅x, y⁆ ^ n.choose 2 =
      inl σ ((torusPairing H c t t * torusCommutatorPairing H c t s) ^ n.choose 2) *
        sectionMap σ (d (t ^ n)) := by
  rw [kpDiagonalCover_pow σ d H c hσ hx, kpDiagonalCover_commutatorElement σ d H c hσ hx hy,
    hA, one_mul, ← map_pow (inl σ) (torusCommutatorPairing H c t s), mul_pow, map_mul]
  have hc : inl σ (torusCommutatorPairing H c t s ^ n.choose 2) ∈
      Subgroup.center σ.Extension := CentralTwoCocycle.inl_mem_center σ _
  rw [mul_assoc, Subgroup.mem_center_iff.mp hc, ← mul_assoc]

end Generic

section Field

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}

/-- The commutator pairing of the root diagonal of `(i, j)` with the sign tuple at `i` is
`H(a, -1)⁻¹`, for a skew-symmetric symbol. -/
theorem torusCommutatorPairing_kpRootDiagonal_sign (H : Fˣ →* Fˣ →* A)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (c : ℤ) {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    torusCommutatorPairing H c (kpRootDiagonal i j a) (Pi.mulSingle i (-1)) = (H a (-1))⁻¹ := by
  classical
  have hdet : (∏ k, kpRootDiagonal i j a k) = 1 := by
    simp only [kpRootDiagonal_apply_eq, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_pi_mulSingle', Finset.mem_univ, ite_true, mul_inv_cancel]
  rw [torusCommutatorPairing_eq H hskew, diagonalDeterminant_apply, hdet]
  simp only [map_one, MonoidHom.one_apply, one_zpow, one_div]
  congr 1
  rw [Finset.prod_eq_single i]
  · simp [kpRootDiagonal_apply hij]
  · intro k _ hk
    rw [Pi.mulSingle_eq_of_ne hk, map_one]
  · simp

/-- **Local root power.** If the cocycle is the torus pairing of a skew-symmetric symbol with
`H(a, -a) = 1` on the diagonal, and every coefficient is killed by the exponent `n`
(`hA : ∀ a, a ^ n = 1`), then for `x` over the root diagonal `α^∨(a)` of a pair `i ≠ j` and `y`
over the sign tuple at `i`, the element `x ^ n * ⁅x, y⁆ ^ (n choose 2)` is the distinguished
section at `α^∨(a) ^ n`. -/
theorem kpDiagonalCover_rootPower_kpRootDiagonal {G : Type*} [Group G]
    (σ : CentralTwoCocycle G A) (d : (Fin r → Fˣ) →* G) (H : Fˣ →* Fˣ →* A) (c : ℤ)
    (hσ : ∀ t s, σ (d t, d s) = torusPairing H c t s)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hneg : ∀ a, H a (-a) = 1)
    {n : ℕ} (hA : ∀ a : A, a ^ n = 1) {i j : Fin r} (hij : i ≠ j) (a : Fˣ) {x y : σ.Extension}
    (hx : x.right = d (kpRootDiagonal i j a)) (hy : y.right = d (Pi.mulSingle i (-1))) :
    x ^ n * ⁅x, y⁆ ^ n.choose 2 = sectionMap σ (d (kpRootDiagonal i j a ^ n)) := by
  rw [kpDiagonalCover_rootPower σ d H c hσ hA hx hy, torusPairing_kpRootDiagonal H c hij,
    torusCommutatorPairing_kpRootDiagonal_sign H hskew c hij]
  have h1 : (H a a)⁻¹ * (H a (-1))⁻¹ = 1 := by
    have h := hneg a
    rw [show -a = (-1) * a by simp, map_mul] at h
    rw [← mul_inv, mul_comm (H a a), h, inv_one]
  rw [h1, one_pow, map_one, one_mul]

end Field

end Langlands.KazhdanPatterson
