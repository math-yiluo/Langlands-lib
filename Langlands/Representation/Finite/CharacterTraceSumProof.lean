import Langlands.Representation.Finite.CharacterTraceSum
import Langlands.Representation.Finite.CharacterTraceProof

/-! # Character averages across a finite family of representations -/

namespace Langlands.FiniteCharacter

universe w u t v

variable {K : Type w} [Field K] {G : Type u} [Group G]
  {ι : Type t} [Fintype ι] {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (c : ι → K) (ρ : ∀ i, Representation K G (V i)) (χ : G →* Kˣ)
  (σ : G ≃* G) (F : ∀ i, V i ≃ₗ[K] V i)
  (hF : ∀ i g v, F i (ρ i g v) = ρ i (σ g) (F i v))

include hF

/-- Invariant characters give the power trace of one fixed family of restrictions. -/
theorem powerTraceSum_restrict [CharZero K] [Fintype G] [∀ i, FiniteDimensional K (V i)]
    (hχ : ∀ g, χ (σ g) = χ g) (n : ℕ) :
    LinearAlgebra.powerTraceSum c (fun i => restrict (ρ i) χ σ (F i) hχ (hF i)) n =
      (∑ g, (χ g : K) * twistedTraceSum c ρ F n g) / (Nat.card G : K) := by
  rw [Nat.card_eq_fintype_card]
  simp only [LinearAlgebra.powerTraceSum, trace_restrict_pow, twistedTraceSum,
    div_eq_mul_inv, ← mul_assoc]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_mul_comm, mul_left_comm (c i)]

omit [Fintype ι] in
theorem pow_intertwines (i : ι) (n : ℕ) (g : G) :
    (F i).toLinearMap ^ n * ρ i g = ρ i ((σ ^ n) g) * (F i).toLinearMap ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (F i).toLinearMap * ρ i ((σ ^ n) g) =
        ρ i (σ ((σ ^ n) g)) * (F i).toLinearMap := LinearMap.ext (hF i _)
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc, pow_succ' σ, MulAut.mul_apply]

/-- Twisted conjugacy invariance follows by cycling a factor through the trace. -/
theorem twistedTraceSum_conjugate (n : ℕ) (h g : G) :
    twistedTraceSum c ρ F n ((σ ^ n) h * g * h⁻¹) = twistedTraceSum c ρ F n g := by
  unfold twistedTraceSum
  refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
  rw [mul_inv_rev, inv_inv, mul_inv_rev, map_mul (ρ i), map_mul (ρ i), ← mul_assoc,
    mul_assoc _ (ρ i ((σ ^ n) h)⁻¹), ← map_inv (σ ^ n),
    ← pow_intertwines ρ σ F hF i n h⁻¹, ← mul_assoc,
    LinearMap.trace_mul_cycle, ← mul_assoc, ← map_mul (ρ i), inv_mul_cancel, map_one, one_mul]

/-- A character not fixed by the current power has vanishing Fourier coefficient. -/
theorem sum_eq_zero_of_moved [Fintype G] (n : ℕ) (hm : ∃ g, χ ((σ ^ n) g) ≠ χ g) :
    (∑ g, (χ g : K) * twistedTraceSum c ρ F n g) = 0 := by
  obtain ⟨h, hh⟩ := hm
  have hne : (χ ((σ ^ n) h) : K) - (χ h : K) ≠ 0 :=
    sub_ne_zero.mpr fun e => hh (Units.ext e)
  refine (mul_eq_zero.mp ?_).resolve_left hne
  rw [sub_mul, sub_eq_zero, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv ((Equiv.mulLeft ((σ ^ n) h)).trans (Equiv.mulRight h⁻¹)) _ _ fun g => ?_
  change _ = (χ h : K) * ((χ ((σ ^ n) h * g * h⁻¹) : K) *
    twistedTraceSum c ρ F n ((σ ^ n) h * g * h⁻¹))
  rw [twistedTraceSum_conjugate c ρ σ F hF, ← mul_assoc (χ h : K), mul_comm (χ h : K),
    ← Units.val_mul, ← map_mul χ, inv_mul_cancel_right, map_mul χ, Units.val_mul, mul_assoc]

/-- Alternating traces in a finite set of degrees. -/
theorem alternatingTraceSum_restrict [CharZero K] [Fintype G] [∀ i, FiniteDimensional K (V i)]
    (d : ι → ℕ) (hχ : ∀ g, χ (σ g) = χ g) (n : ℕ) :
    LinearAlgebra.powerTraceSum (fun i => (-1 : K) ^ d i)
        (fun i => restrict (ρ i) χ σ (F i) hχ (hF i)) n =
      (∑ g, (χ g : K) * ∑ i, (-1 : K) ^ d i *
        LinearMap.trace K (V i) (ρ i g⁻¹ * (F i).toLinearMap ^ n)) / (Nat.card G : K) :=
  powerTraceSum_restrict (fun i => (-1 : K) ^ d i) ρ χ σ F hF hχ n

omit hF in
theorem characterTraceSum : CharacterTraceSumStatement.{w,u,t,v} := by
  intro K _ _ G _ _ ι _ V _ _ _ c ρ χ σ F hF
  exact ⟨powerTraceSum_restrict c ρ χ σ F hF, sum_eq_zero_of_moved c ρ χ σ F hF⟩

omit hF in
/-- For a commutative group, invariance under the change of trivialization
`g ↦ h g (σⁿ h)⁻¹` used for the twisted point groupoid. -/
theorem twistedTraceSum_change {B : Type*} [CommGroup B]
    (A : ∀ i, Representation K B (V i)) (τ : B ≃* B)
    (he : ∀ i b v, F i (A i b v) = A i (τ b) (F i v)) (n : ℕ) (h g : B) :
    twistedTraceSum c A F n (h * g * ((τ ^ n) h)⁻¹) = twistedTraceSum c A F n g := by
  have e := twistedTraceSum_conjugate c A τ F he n h⁻¹ g
  rw [map_inv, inv_inv, mul_comm _ g, mul_comm _ h, ← mul_assoc] at e
  exact e

end Langlands.FiniteCharacter
