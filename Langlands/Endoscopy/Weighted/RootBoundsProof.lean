import Langlands.Endoscopy.Weighted.RootBounds
import Langlands.Endoscopy.Weighted.RegularNormalizationProof
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # Large primes and the numerical conditions on restricted roots -/

open Langlands.CharZeroLocalField Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

open Polynomial in
/-- The prime cyclotomic factor divides the minimal polynomial, hence the
characteristic polynomial, once the action is nontrivial. -/
theorem primeOrderDimension : PrimeOrderDimensionStatement := by
  intro p n hp g hg hne
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : minpoly ℚ g ∣ cyclotomic p ℚ * (X - 1) := by
    rw [cyclotomic_prime_mul_X_sub_one, minpoly.dvd_iff]
    simp [hg]
  have hcycl : cyclotomic p ℚ ∣ minpoly ℚ g := by
    by_contra h
    have hcop := (cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd.mpr h
    have hlin := hcop.symm.dvd_of_dvd_mul_left hdiv
    rw [minpoly.dvd_iff] at hlin
    exact hne (by simpa [sub_eq_zero] using hlin)
  have hdeg := natDegree_le_of_dvd (hcycl.trans g.minpoly_dvd_charpoly) g.charpoly_monic.ne_zero
  simpa [natDegree_cyclotomic, Nat.totient_prime hp] using hdeg

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {rank dim : ℕ}

/-- The dimension term alone in the exponential bound suffices here. -/
theorem ExponentialBound.dim_add_one_lt (h : ExponentialBound F rank dim) :
    dim + 1 < residueChar F := by
  obtain ⟨e, ψ, he, _, _, hp⟩ := h
  have hle := (le_max_right ψ dim).trans (Nat.le_mul_of_pos_right _ he)
  exact lt_of_le_of_lt (Nat.add_le_add_right hle 1) hp

/-- A prime divisor of a finite matrix order gives a nontrivial power killed by
that prime, and changing coefficients to the rationals preserves nontriviality. -/
private theorem prime_divisor_order {n p : ℕ} (θ : Matrix (Fin n) (Fin n) ℤ)
    (hθ : 0 < orderOf θ) (hp : p.Prime) (hdvd : p ∣ orderOf θ) : p - 1 ≤ n := by
  obtain ⟨k, hk⟩ := hdvd
  have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hθ : 0 < p * k)
  have hklt : k < orderOf θ := by
    rw [hk]
    exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos)
  let ι : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  refine primeOrderDimension p n hp (ι (θ ^ k)) ?_ ?_
  · rw [← map_pow, ← pow_mul, mul_comm k, ← hk, pow_orderOf_eq_one, map_one]
  · have hinj : Function.Injective ι := Matrix.map_injective (Int.cast_injective (α := ℚ))
    rw [← map_one ι]
    exact hinj.ne (pow_ne_one_of_lt_orderOf hkpos.ne' hklt)

/-- A nonzero moving determinant is a unit since the matrix order is prime to
the residue characteristic. -/
theorem movingOrder : MovingOrderStatement.{t} := by
  intro F _ _ _ _ _ rank dim h n hn θ hθ
  have hm := orderOf_pos_iff.mpr hθ
  have hp : ¬ residueChar F ∣ orderOf θ := by
    intro hdvd
    have hle := (prime_divisor_order θ hm (residueChar_prime F) hdvd).trans hn
    have hlt := h.dim_add_one_lt
    omega
  exact ⟨hm, hp, movingDeterminant F n (orderOf θ) hm hp θ (pow_orderOf_eq_one θ)⟩

namespace RestrictedCharacters

variable {I J : Type} [Fintype I] [Fintype J] {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)}
  {D : J → I → ℤ} (R : RestrictedCharacters S S' D)

include R

/-- Sum absolute simple coefficients over the fibers of each relative direction. -/
theorem smallRootCoordinates : SmallRootCoordinates S := by
  classical
  refine ⟨R.rank, R.Δ, R.independent, ?_⟩
  intro α hα
  rw [R.source, Finset.mem_erase, Finset.mem_image] at hα
  obtain ⟨hne, β, _, rfl⟩ := hα
  let c := fun j => ∑ e, if R.orbit e = some j then R.coeff β e else 0
  have heq (i : I) : R.r β i = ∑ j, c j * R.Δ j i := by
    rw [R.restrict]
    simp only [c, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_ite, ite_mul]
  refine ⟨c, ?_, ?_, heq⟩
  · intro hz
    apply hne
    funext i
    simp [heq, hz]
  · intro j
    refine (Int.natAbs_sum_le _ _).trans (le_trans (Finset.sum_le_sum ?_) (R.orbit_bounds β j))
    intro e _
    by_cases h : R.orbit e = some j
    · simpa [h] using R.bounds β e
    · simp [h]

/-- Pairing with a lift recovers a nonzero integral multiple of each coordinate. -/
theorem pullReal_injective : Function.Injective (pullReal D) := by
  classical
  intro x y hxy
  funext j
  obtain ⟨v, hv, hz⟩ := R.lifts j
  have pair (z : J → ℝ) :
      ∑ i, pullReal D z i * (v i : ℝ) = ((∑ i, D j i * v i : ℤ) : ℝ) * z j := by
    calc
      _ = ∑ k, ((∑ i, D k i * v i : ℤ) : ℝ) * z k := by
        simp only [pullReal, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum, Int.cast_mul,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
      _ = _ := Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun k _ h => by simp [hz k h]
  apply mul_left_cancel₀ (Int.cast_ne_zero.mpr hv : ((∑ i, D j i * v i : ℤ) : ℝ) ≠ 0)
  rw [← pair, ← pair, hxy]

/-- A character with zero pullback is zero, by extending the equality to the reals. -/
private theorem pullChar_ne_zero {α : J → ℤ} (hα : α ∈ S') : pullChar D α ≠ 0 := by
  intro h
  have he : pullReal D (fun j => (α j : ℝ)) = pullReal D 0 := by
    rw [map_zero]
    funext i
    change ∑ j, (D j i : ℝ) * (α j : ℝ) = 0
    have hi := congrFun h i
    change ∑ j, D j i * α j = 0 at hi
    exact_mod_cast hi
  have hz := R.pullReal_injective he
  have hzero : α = 0 := by
    funext j
    exact Int.cast_injective (α := ℝ) (by simpa using congrFun hz j)
  exact R.target (hzero ▸ hα)

/-- The restrictions supplying the norm or doubled norm belong to the source family. -/
theorem twistRoots (hp : 5 < residueChar F)
    (hperiod : ∀ β, ¬ residueChar F ∣ Function.minimalPeriod R.θ β) : TwistRoots F S S' D := by
  classical
  refine ⟨hp, R.pullReal_injective, R.B, inferInstance, R.θ, R.r, R.invariant, hperiod, ?_⟩
  intro α hα
  obtain ⟨β, he⟩ := R.norms α hα
  refine ⟨β, ?_, he⟩
  simp only [R.source, Finset.mem_erase]
  refine ⟨?_, Finset.mem_image_of_mem R.r (Finset.mem_univ β)⟩
  intro hz
  apply R.pullChar_ne_zero hα
  simpa [restrictedNorm_eq R.θ R.r R.invariant, hz] using he

end RestrictedCharacters

/-- A positive exponent prime to the residue characteristic has absolute value one. -/
private theorem unitPower_of_not_dvd [CharZero F] {m : ℕ} (hm : 0 < m)
    (hp : ¬ residueChar F ∣ m) : UnitPower F m := by
  let x := Units.mk0 (m : F) (Nat.cast_ne_zero.mpr hm.ne')
  refine ⟨hm, residueNormalizedAbsoluteValue_unit F x ?_⟩
  rw [Valuation.mem_unitGroup_iff]
  exact valuation_natCast_eq_one F hp

/-- Every orbit length is bounded by the number of absolute roots. Multiplication
by two still gives a unit even if the doubled length exceeds the dimension. -/
theorem restrictedCharacter : RestrictedCharacterStatement.{t} := by
  intro F _ _ _ _ _ rank dim h hp I J _ _ S S' D R hcard
  have hpos (β : R.B) : 0 < Function.minimalPeriod R.θ β :=
    Function.minimalPeriod_pos_iff_mem_periodicPts.mpr (R.θ.injective.mem_periodicPts β)
  have hperiod (β : R.B) : ¬ residueChar F ∣ Function.minimalPeriod R.θ β := by
    apply Nat.not_dvd_of_pos_of_lt (hpos β)
    exact lt_of_le_of_lt (Function.minimalPeriod_le_card.trans hcard)
      (lt_trans (Nat.lt_succ_self _) h.dim_add_one_lt)
  refine ⟨R.smallRootCoordinates, R.twistRoots hp hperiod, fun β =>
    ⟨unitPower_of_not_dvd (hpos β) (hperiod β), ?_⟩⟩
  refine unitPower_of_not_dvd (Nat.mul_pos (by decide) (hpos β)) fun hd => ?_
  rcases (residueChar_prime F).dvd_mul.mp hd with htwo | horbit
  · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega) htwo
  · exact hperiod β horbit

/-- The matrix and restricted-root bounds for central shifts. -/
theorem rootBounds : RootBoundsStatement.{t} :=
  ⟨primeOrderDimension, movingOrder, restrictedCharacter⟩

end Langlands.Endoscopy.Weighted.Unramified
