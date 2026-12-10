import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeSeries
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeReductionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceProof

/-! # Kazhdan–Patterson, Proposition II.3.2: adjoining a prime to the set of places -/

noncomputable section

set_option autoImplicit false

open Langlands.Global Langlands.Global.HeckeDivisor
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson

open KPRankTwoGaussPrime KPRankTwoGaussFactor

local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

/-- Kazhdan–Patterson, Proposition II.3.2, in the half-plane of absolute convergence. -/
theorem kpRankTwoGaussPrimeReduction : KPRankTwoGaussPrimeReductionStatement.{u} := by
  classical
  intro K _ _ _ n _ hζ S _ htame ε hε ψ hψ v hvS π hπS hπ hunit X hX S' ℓ X₀ hπpow φ φ' χ hχ
    hχ' σ hσ h32
  have hπ0 : (π : K) ≠ 0 := π.ne_zero
  let a : Kˣ := Units.mk0 (X : K) (fun h => hX (Subtype.ext h))
  have hℓ : (ℓ : ℤ) = principalDivisor a v :=
    Int.toNat_of_nonneg
      (KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem (a := a) X.2 hvS)
  have hXv : v.valuation K (X : K) = WithZero.exp (-(ℓ : ℤ)) :=
    valuation_eq_exp_toNat (a := a) (w := v) (X.2 v hvS)
  have hX₀u : X₀ = ((a * (π ^ ℓ)⁻¹ : Kˣ) : K) := by
    simp only [X₀, a, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_mk0, div_eq_mul_inv]
  have hX₀S : X₀ ∈ R[K, S] := by
    rw [hX₀u, mem_integer_iff_principalDivisor]
    intro w hw
    rw [principalDivisor_mul_apply, principalDivisor_inv_apply, principalDivisor_pow_apply,
      hπ w hw]
    split_ifs with hwv
    · rw [hwv, ← hℓ]
      linarith
    · have := KPRankTwoGaussSummability.principalDivisor_nonneg_of_mem (a := a) X.2 hw
      linarith
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : R[K, S'], (X₁ : K) = X :=
    ⟨⟨X, fun w hw => X.2 w (not_mem_of_not_mem_insert (v := v) (S := S) hw)⟩, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : R[K, S'], (X₂ : K) = X₀ * (π : K) ^ ((n : ℤ) - ℓ - 2) :=
    ⟨⟨X₀ * (π : K) ^ ((n : ℤ) - ℓ - 2), fun w hw => by
      have hwS : w ∉ S := not_mem_of_not_mem_insert (v := v) (S := S) hw
      rw [map_mul, map_zpow₀,
        valuation_prime_of_ne hπ hwS (ne_of_not_mem_insert (v := v) (S := S) hw), one_zpow,
        mul_one]
      exact hX₀S w hwS⟩, rfl⟩
  have hX₂' : (X₂ : K) = (X : K) * (π : K) ^ ((n : ℤ) - 2 * (ℓ + 1)) := by
    rw [hX₂]
    show (X : K) / (π : K) ^ ℓ * (π : K) ^ ((n : ℤ) - ℓ - 2) = _
    rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg, mul_assoc, ← zpow_add₀ hπ0]
    congr 2
    ring
  refine ⟨X₁, X₂, hX₁, hX₂, ?_⟩
  intro T T₁ T₂ p P hP
  have hsum :=
    (kpRankTwoGaussDirichletConvergence K n hζ S htame φ).2.2 ε hε ψ hψ X hX T σ hσ h32
  have hmain := tsum_term_eq hζ hvS hπ hπS htame ε hε hψ hunit X hXv
    (pow_mem_locallyNthPowers π S n) hπpow hχ hχ' T hsum X₁ X₂ hX₁ hX₂' T₁ T₂
  have hp : p ≠ 0 := fun h => π.ne_zero (congrArg (fun x : R[K, S] => (x : K)) h)
  have hR : kpRestrictedGaussSum hζ (ε ^ (ℓ + 1)) ψ S X₀ p hp P =
      gaussLocalK hζ S (ε ^ (ℓ + 1)) ψ ((X : K) / (π : K) ^ ℓ) π v := by
    refine (kpRestrictedGaussSum_eq_gaussProd hζ htame (ε ^ (ℓ + 1)) hψ ⟨X₀, hX₀S⟩ p hp P
      hP).trans ?_
    have hu : unitOf p hp = π := Units.ext rfl
    have hdp : divisorPlaces S π = {v} := by
      ext w
      rw [mem_divisorPlaces, Finset.mem_singleton]
      constructor
      · rintro ⟨hwS, hlt⟩
        by_contra hwv
        rw [valuation_prime_of_ne hπ hwS hwv] at hlt
        exact lt_irrefl _ hlt
      · rintro rfl
        refine ⟨hvS, ?_⟩
        rw [valuation_prime_self hvS hπ]
        exact WithZero.exp_lt_one_iff.mpr (by norm_num)
    rw [hu, gaussProd, hdp, Finset.prod_singleton]
  have hcoef : ∀ z : ℂ, kpGaussPrimeReductionCoefficient (Ideal.absNorm v.asIdeal) n ℓ z =
      ∑ j ∈ Finset.range (ℓ / n + 1),
        (if n * j = 0 then 1 else
          ((Ideal.absNorm v.asIdeal ^ (n * j) - Ideal.absNorm v.asIdeal ^ (n * j - 1) : ℕ) :
            ℂ)) * z ^ j := by
    intro z
    unfold kpGaussPrimeReductionCoefficient
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, NeZero.ne n]
  dsimp only
  simp only [kpGaussDirichletSeries]
  rw [hmain, hR, hcoef, Nat.cast_pow]
  ring

end Langlands.KazhdanPatterson
