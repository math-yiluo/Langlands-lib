import Langlands.Algebra.PerfectFieldWittCovector
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-! # The fraction quotient description of Witt covectors over a perfect field -/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.WittCovector

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "ι" => algebraMap W L
local notation "A" => LinearMap.range (Algebra.linearMap W L)
local notation "Q" => L ⧸ A
local notation "φ" => WittVector.frobeniusEquiv p k
local notation "σ" => WittVector.FractionRing.frobenius p k

namespace FieldComparison

/-- Write a stage element as a multiple of the unit for the twisted action. -/
private def scalar (n : ℕ) : W →ₗ[W] Stage p k k n where
  toFun := stageScalar p k k n
  map_add' := map_add _
  map_smul' := map_mul _

private theorem scalar_eq (n : ℕ) (x : W) :
    scalar p k n x = WittVector.truncate (n + 1) (inverseFrobeniusIter p k n x) := by
  change WittVector.truncate (n + 1) (WittVector.map (RingHom.id k)
    (inverseFrobeniusIter p k n x)) = _
  rw [WittVector.map_id]
  rfl

private theorem scalar_surj (n : ℕ) : Function.Surjective (scalar p k n) := by
  intro z
  obtain ⟨x, hx⟩ := WittVector.truncate_surjective p (n + 1) k z
  exact ⟨(inverseFrobeniusIter p k n).symm x, by
    rw [scalar_eq, RingEquiv.apply_symm_apply]; exact hx⟩

private theorem scalar_zero (n : ℕ) (x : W) :
    scalar p k n x = 0 ↔ (p : W) ^ (n + 1) ∣ x := by
  rw [scalar_eq]
  change WittVector.truncate (n + 1) _ = (0 : TruncatedWittVector p (n + 1) k) ↔ _
  rw [← RingHom.mem_ker, WittVector.mem_ker_truncate,
    ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero, Ideal.mem_span_singleton]
  let t := inverseFrobeniusIter p k n
  constructor
  · intro h
    simpa [t] using map_dvd t.symm h
  · intro h
    simpa [t] using map_dvd t h

private def numerator (n : ℕ) : W →ₗ[W] Q where
  toFun x := (A).mkQ (ι x / (p : L) ^ (n + 1))
  map_add' x y := by rw [map_add, add_div, map_add]
  map_smul' a x := by
    change (A).mkQ (ι (a * x) / _) = a • (A).mkQ _
    rw [map_mul, mul_div_assoc, ← map_smul, Algebra.smul_def]

omit [PerfectRing k p] in
private theorem numerator_zero (n : ℕ) (x : W) :
    numerator p k n x = 0 ↔ (p : W) ^ (n + 1) ∣ x := by
  change (A).mkQ (ι x / (p : L) ^ (n + 1)) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  have hp := pow_ne_zero (n + 1) (WittVector.FractionRing.p_nonzero p k)
  change (∃ y : W, ι y = ι x / (p : L) ^ (n + 1)) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, IsFractionRing.injective W L ?_⟩
    rw [map_mul, map_pow, map_natCast, mul_comm, ← (eq_div_iff hp).mp hy]
  · rintro ⟨y, rfl⟩
    refine ⟨y, (eq_div_iff hp).mpr ?_⟩
    rw [map_mul, map_pow, map_natCast, mul_comm]

private theorem ker_le (n : ℕ) :
    LinearMap.ker (scalar p k n) ≤ LinearMap.ker (numerator p k n) := by
  intro x hx
  rw [LinearMap.mem_ker, numerator_zero, ← scalar_zero]
  exact hx

private def stage (n : ℕ) : Stage p k k n →ₗ[W] Q :=
  LinearMap.liftOfSurjective (scalar_surj p k n) ⟨numerator p k n, ker_le p k n⟩

private theorem stage_scalar (n : ℕ) (x : W) :
    stage p k n (scalar p k n x) = (A).mkQ (ι x / (p : L) ^ (n + 1)) :=
  LinearMap.equivOfSurjective_apply (scalar_surj p k n) (ker_le p k n)

private theorem scalar_unit (n : ℕ) (x : W) :
    scalar p k n x = x • (1 : Stage p k k n) := by
  change stageScalar p k k n x = stageScalar p k k n x * 1
  rw [mul_one]

private theorem step_one (n : ℕ) :
    stageStep p k k n 1 = scalar p k (n + 1) p := by
  have hv : WittVector.verschiebung (1 : W) = p := by
    simpa using WittVector.verschiebung_frobenius (1 : W)
  rw [scalar_eq, map_natCast]
  change TruncatedWitt.verschiebung (n + 1) (1 : TruncatedWittVector p (n + 1) k) = _
  simpa only [map_one, hv] using TruncatedWitt.verschiebung_truncate (n + 1) (1 : W)

private theorem stage_step (n : ℕ) (z : Stage p k k n) :
    stage p k (n + 1) (stageStep p k k n z) = stage p k n z := by
  obtain ⟨x, rfl⟩ := scalar_surj p k n z
  have hs : stageStep p k k n (scalar p k n x) = scalar p k (n + 1) (x * p) := by
    rw [scalar_unit, map_smul, step_one, ← map_smul]
    rfl
  rw [hs, stage_scalar, stage_scalar, map_mul, map_natCast, pow_succ _ (n + 1),
    mul_div_mul_right _ _ (WittVector.FractionRing.p_nonzero p k)]

private theorem stage_transition (i j : ℕ) (h : i ≤ j) (z : Stage p k k i) :
    stage p k j (transition p k k i j h z) = stage p k i z := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_refl, LinearMap.id_apply]
  | succ j h ih => rw [transition_succ p k k h, LinearMap.comp_apply, stage_step, ih]

private def comparison : EventuallyZero p k k →ₗ[W] Q :=
  DirectLimit.Module.lift W ℕ (Stage p k k) (transition p k k) (stage p k) (stage_transition p k)

private theorem comparison_scalar (n : ℕ) (x : W) :
    comparison p k (ofStage p k k n (scalar p k n x)) = (A).mkQ (ι x / (p : L) ^ (n + 1)) :=
  stage_scalar p k n x

private theorem comparison_injective : Function.Injective (comparison p k) := by
  rw [injective_iff_map_eq_zero]
  intro z
  obtain ⟨n, w, rfl⟩ := exists_ofStage p k k z
  obtain ⟨x, rfl⟩ := scalar_surj p k n w
  rw [comparison_scalar]
  change numerator p k n x = 0 → _
  rw [numerator_zero, ← scalar_zero]
  intro h
  rw [h, map_zero]

/-- Use a strictly positive denominator exponent even for integral representatives. -/
private theorem represent (y : L) : ∃ (n : ℕ) (x : W), y = ι x / (p : L) ^ (n + 1) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective W y
  obtain ⟨n, u, hu⟩ := WittVector.exists_eq_pow_p_mul' b (nonZeroDivisors.ne_zero hb)
  refine ⟨n, a * ↑u⁻¹ * p, ?_⟩
  have hp := WittVector.FractionRing.p_nonzero p k
  rw [map_mul _ _ (p : W), map_natCast, pow_succ, mul_div_mul_right _ _ hp]
  rw [div_eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (pow_ne_zero _ hp),
    hu, map_mul, map_mul, map_pow, map_natCast]
  calc
    _ = ι a * (p : L) ^ n * ι ((↑u⁻¹ : W) * ↑u) := by rw [Units.inv_mul, map_one, mul_one]
    _ = _ := by rw [map_mul, mul_mul_mul_comm]

private theorem comparison_surjective : Function.Surjective (comparison p k) := by
  intro z
  obtain ⟨y, rfl⟩ := (A).mkQ_surjective z
  obtain ⟨n, x, rfl⟩ := represent p k y
  exact ⟨_, comparison_scalar p k n x⟩

private theorem frobenius_scalar (n : ℕ) (x : W) :
    frobenius p k k (ofStage p k k n (scalar p k n x)) =
      ofStage p k k n (scalar p k n (φ x)) := by
  have h : frobenius p k k (ofStage p k k n 1) = ofStage p k k n 1 := by
    rw [frobenius_ofStage]
    exact congrArg (ofStage p k k n) (map_one (TruncatedWitt.frobenius (p := p) (R := k) (n + 1)))
  rw [scalar_unit, scalar_unit, map_smul, map_smulₛₗ, h, map_smul]
  rfl

private theorem comparison_frobenius (z : EventuallyZero p k k) (y : L)
    (h : comparison p k z = (A).mkQ y) :
    comparison p k (frobenius p k k z) = (A).mkQ (σ y) := by
  obtain ⟨n, x, rfl⟩ := represent p k y
  have hz := comparison_injective p k (h.trans (comparison_scalar p k n x).symm)
  have he : σ (ι x) = ι (φ x) := IsFractionRing.ringEquivOfRingEquiv_algebraMap φ x
  rw [hz, frobenius_scalar, comparison_scalar, map_div₀ σ, he, map_pow σ, map_natCast σ]

private theorem comparison_verschiebung (z : EventuallyZero p k k) (y : L)
    (h : comparison p k z = (A).mkQ y) :
    comparison p k (verschiebung p k k z) = (A).mkQ ((p : L) * (σ).symm y) := by
  obtain ⟨w, hw⟩ := comparison_surjective p k ((A).mkQ ((σ).symm y))
  have hf := comparison_frobenius p k w _ hw
  rw [RingEquiv.apply_symm_apply, ← h] at hf
  rw [← comparison_injective p k hf, verschiebung_frobenius, map_nsmul, hw,
    ← map_nsmul, nsmul_eq_mul]

end FieldComparison

open FieldComparison in
/-- Over a perfect field the normalized comparison identifies covector Frobenius and
Verschiebung with fraction Frobenius and `p` times its inverse. -/
theorem perfectFieldCovector (p : ℕ) [Fact p.Prime] (k : Type u) [Field k]
    [CharP k p] [PerfectRing k p] : PerfectFieldCovectorStatement p k := by
  refine ⟨LinearEquiv.ofBijective (comparison p k)
    ⟨comparison_injective p k, comparison_surjective p k⟩, comparison_scalar p k, ?_⟩
  exact fun z y h => ⟨comparison_frobenius p k z y h, comparison_verschiebung p k z y h⟩

end Langlands.WittCovector

end
