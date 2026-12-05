import Langlands.BaseChange.TameHoweFactorization

/-! # Relative root differences in a tame Howe factorization

The root factors in Waldspurger VII 3 can be compared before forming their products. For the
minimal factor of a tame Howe factorization, unequal images under two embeddings contribute
relative root differences of norm one. Equal images cancel from the ratio, leaving the
relative root difference of the principal unit.
-/

noncomputable section

open IsLocalRing ValuativeRel Langlands.BushnellKutzko
open Langlands.BaseChange.TameHoweFactorization
open scoped NNReal

namespace Langlands.BaseChange

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {K : Type v} [Field K] [Algebra F K] [FiniteDimensional F K]
  {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]

local notation "𝒪ₖ" => subfieldIntegers F K
local notation "𝒪ₗ" => subfieldIntegers F L

local instance baseNorm : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance baseComplete : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance baseUltrametric : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F

private theorem residue_mapIntegralClosure_eq_one (f : K →ₐ[F] L) (y : 𝒪ₖ)
    (hy : y - 1 ∈ subfieldMaximalIdeal F K) :
    letI := subfieldIntegers_isDiscreteValuationRing F L
    residue 𝒪ₗ ((f.restrictScalars 𝒪[F]).mapIntegralClosure y) = 1 := by
  let := subfieldIntegers_isDiscreteValuationRing F K
  let := subfieldIntegers_isDiscreteValuationRing F L
  let g : 𝒪ₖ →ₐ[𝒪[F]] 𝒪ₗ := (f.restrictScalars 𝒪[F]).mapIntegralClosure
  rw [subfieldMaximalIdeal_eq] at hy
  have hmem : g (y - 1) ∈ maximalIdeal 𝒪ₗ := by
    have hy' := (mem_maximalIdeal_iff_not_isIntegral_inv (y - 1 : 𝒪ₖ).2).mp hy
    apply (mem_maximalIdeal_iff_not_isIntegral_inv (g (y - 1)).2).mpr
    intro hne hinv
    apply hy'
    · exact fun hz => hne (show f ((y - 1 : 𝒪ₖ) : K) = 0 by rw [hz, map_zero])
    · apply (isIntegral_algHom_iff (f.restrictScalars 𝒪[F]) f.injective).mp
      change IsIntegral 𝒪[F] (f ((y - 1 : 𝒪ₖ) : K))⁻¹ at hinv
      simpa only [AlgHom.restrictScalars_apply, map_inv₀] using hinv
  rw [map_sub, map_one, ← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero] at hmem
  exact hmem

private theorem norm_coe_of_isUnit_subfieldInteger (z : 𝒪ₗ) (hz : IsUnit z) :
    letI := LocalField.FiniteExtension.normedField F L
    ‖(z : L)‖ = 1 := by
  let := LocalField.FiniteExtension.normedField F L
  let := LocalField.FiniteExtension.valuativeRel F L
  let v := LocalGalois.spectralValuation F L
  let : v.Compatible := Valuation.Compatible.ofValuation v
  have h := (Valuation.integer.integers (valuation L)).isUnit_iff_valuation_eq_one.mp
    (hz.map (subfieldIntegerEquiv F L).toRingHom)
  have hv : v (z : L) = 1 :=
    (ValuativeRel.isEquiv v (valuation L)).eq_one_iff_eq_one.mpr h
  exact congrArg (fun r : ℝ≥0 => (r : ℝ)) hv

open scoped Classical in
/-- In `γ = δ y` with `y` principal and a power of `δ` in `F` with exponent invertible in `𝒪_F`,
the norm of
`τ(γ)/σ(γ) - 1` is one if the embeddings disagree on `δ`. If they agree on `δ`, it is
the norm of `τ(y)/σ(y) - 1`. -/
theorem norm_relativeRootDifference_of_howeFactorization
    (σ τ : K →ₐ[F] L) {δ : Kˣ} {y : 𝒪ₖ} (hy : y - 1 ∈ subfieldMaximalIdeal F K)
    {N : ℕ} (hN : IsUnit (N : 𝒪[F])) {c : F}
    (hδ : (δ : K) ^ N = algebraMap F K c) :
    letI := LocalField.FiniteExtension.normedField F L
    ‖τ ((δ : K) * y) / σ ((δ : K) * y) - 1‖ =
      if σ (δ : K) = τ (δ : K) then ‖τ (y : K) / σ (y : K) - 1‖ else 1 := by
  classical
  let := LocalField.FiniteExtension.normedField F L
  let := subfieldIntegers_isDiscreteValuationRing F L
  let yσ : 𝒪ₗ := (σ.restrictScalars 𝒪[F]).mapIntegralClosure y
  let yτ : 𝒪ₗ := (τ.restrictScalars 𝒪[F]).mapIntegralClosure y
  have hyσ : residue 𝒪ₗ yσ = 1 := residue_mapIntegralClosure_eq_one σ y hy
  have hyτ : residue 𝒪ₗ yτ = 1 := residue_mapIntegralClosure_eq_one τ y hy
  have hyσu : IsUnit yσ := (residue_ne_zero_iff_isUnit yσ).mp (hyσ ▸ one_ne_zero)
  have hσδ : σ (δ : K) ≠ 0 := (map_ne_zero σ).mpr δ.ne_zero
  have hσy : σ (y : K) ≠ 0 := fun h => hyσu.ne_zero (Subtype.ext h)
  have hratio : τ ((δ : K) * y) / σ ((δ : K) * y) - 1 =
      ((τ (δ : K) / σ (δ : K)) * τ (y : K) - σ (y : K)) / σ (y : K) := by
    rw [map_mul, map_mul]
    field_simp
  by_cases heq : σ (δ : K) = τ (δ : K)
  · rw [ite_eq_left heq, hratio, ← heq, div_self hσδ, one_mul, sub_div, div_self hσy]
  · have hN0 : N ≠ 0 := fun h => by simp [h] at hN
    have hpow (f : K →ₐ[F] L) : (f (δ : K)) ^ N = algebraMap F L c := by
      rw [← map_pow, hδ, AlgHom.commutes]
    have hroot : (τ (δ : K) / σ (δ : K)) ^ N = 1 := by
      rw [div_pow, hpow τ, ← hpow σ, div_self (pow_ne_zero _ hσδ)]
    let r : 𝒪ₗ := ⟨_, isIntegral_of_pow_eq_one hN0 hroot⟩
    have hr : r ^ N = 1 := Subtype.ext hroot
    have hrRes : residue 𝒪ₗ r ≠ 1 := by
      intro h
      have hN' : IsUnit (N : 𝒪ₗ) := by simpa using hN.map (algebraMap 𝒪[F] 𝒪ₗ)
      have hmem : r - 1 ∈ maximalIdeal 𝒪ₗ :=
        (residue_eq_zero_iff _).mp (by rw [map_sub, h, map_one, sub_self])
      have hrOne := eq_one_of_pow_eq_one_of_sub_one_mem hN' hr hmem
      exact heq ((div_eq_one_iff_eq hσδ).mp (congrArg Subtype.val hrOne)).symm
    have hunit : IsUnit (r * yτ - yσ) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      rw [map_sub, map_mul, hyτ, hyσ, mul_one]
      exact sub_ne_zero.mpr hrRes
    rw [ite_eq_right heq, hratio, norm_div]
    change ‖((r * yτ - yσ : 𝒪ₗ) : L)‖ / ‖(yσ : L)‖ = 1
    rw [norm_coe_of_isUnit_subfieldInteger _ hunit, norm_coe_of_isUnit_subfieldInteger _ hyσu,
      div_one]

open scoped Classical in
/-- The product of relative root differences retains precisely the factors for embedding
pairs that agree on the minimal factor. -/
def HoweFactorizationRootDifferencesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (K : Type v) [Field K] [Algebra F K] [FiniteDimensional F K]
    (L : Type w) [Field L] [Algebra F L] [FiniteDimensional F L]
    (δ : Kˣ) (y : subfieldIntegers F K),
    y - 1 ∈ subfieldMaximalIdeal F K →
    ∀ (N : ℕ) (c : F), IsUnit (N : 𝒪[F]) → (δ : K) ^ N = algebraMap F K c →
    ∀ S : Finset ((K →ₐ[F] L) × (K →ₐ[F] L)),
    letI := LocalField.FiniteExtension.normedField F L
    ∏ p ∈ S, ‖p.2 ((δ : K) * y) / p.1 ((δ : K) * y) - 1‖ =
      ∏ p ∈ S.filter (fun p => p.1 (δ : K) = p.2 (δ : K)), ‖p.2 (y : K) / p.1 (y : K) - 1‖

/-- Proof of `HoweFactorizationRootDifferencesStatement`. -/
theorem howeFactorizationRootDifferences : HoweFactorizationRootDifferencesStatement.{u, v, w} := by
  intro F _ _ _ _ K _ _ _ L _ _ _ δ y hy N c hN hδ S
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun p _ =>
    norm_relativeRootDifference_of_howeFactorization p.1 p.2 hy hN hδ

end Langlands.BaseChange
