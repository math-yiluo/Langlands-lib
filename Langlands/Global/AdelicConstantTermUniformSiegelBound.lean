import Langlands.Global.AdelicSiegelWeightedAverage
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction

/-! # Uniform logarithmic Siegel bounds under constant-term averaging -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints AdelicSiegelFactors PositiveRealTorus
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (j : T₀ ⟶ fam.T)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "aG" => positiveMap F G fam.T fam.i T₀ j
local notation "chamber" => weakSimpleRootChamber F T₀ fam.T j G fam.i fam.ν
local notation "δ" => siegelModulus F G fam.T fam.i fam.ν T₀ j
local notation "σ" => adelicLogHeight F G rho

/-- A uniform logarithmic Siegel bound with a fixed degree passes to the standard
constant term. The bounds for the family are required on every compact set of
right factors at the given weak chamber threshold. -/
def ConstantTermUniformSiegelBoundStatement : Prop :=
  IsSiegelAlgebraicSetup F G fam.T fam.i fam.ν T₀ j → IsClosedSubgroup rho →
  ∀ (J : StandardIndex F G fam.i fam.ν) (t : ℝ≥0ˣ) (m : ℕ)
    (X : Type) (C : Set X) (f : X → A → ℂ),
    (∀ x ∈ C, IsLeftInvariantUnder F G (rationalSubgroup F G) (f x)) →
    (∀ Ω : Set A, IsCompact Ω → ∃ B : ℝ,
      ∀ x ∈ C, ∀ a ∈ chamber t, ∀ w ∈ Ω,
        ‖f x (aG a * w)‖ ≤ B * Real.sqrt (δ a) * σ (aG a * w) ^ m) →
    ∀ Ω : Set A, IsCompact Ω → ∃ B ≥ 0,
      ∀ x ∈ C, ∀ a ∈ chamber t, ∀ w ∈ Ω,
        ‖fam.constantTerm J (f x) (aG a * w)‖ ≤ B * Real.sqrt (δ a) * σ (aG a * w) ^ m

set_option maxHeartbeats 1200000 in
theorem constantTermUniformSiegelBound : fam.ConstantTermUniformSiegelBoundStatement j rho := by
  intro hsetup hρ J t m X C f hinv hf Ω hΩ
  obtain ⟨D, hD, haverage⟩ := fam.exists_compact_siegelRightFactors_constantTerm j rho hsetup hρ J t Ω hΩ
  obtain ⟨L, hL, hright⟩ := exists_adelicLogHeight_mul_le rho hρ hD
  obtain ⟨M, hM, hback⟩ := exists_adelicLogHeight_mul_le rho hρ hΩ.inv
  obtain ⟨B, hB⟩ := hf D hD
  have hs (g : A) : 0 ≤ σ g := zero_le_one.trans (one_le_adelicLogHeight rho g)
  let B' := |B| * L ^ m
  have hB' : 0 ≤ B' := mul_nonneg (abs_nonneg B) (pow_nonneg (zero_le_one.trans hL) m)
  refine ⟨B' * M ^ m, mul_nonneg hB' (pow_nonneg (zero_le_one.trans hM) m), fun x hx a ha w hw => ?_⟩
  have hfBound (a' : intrinsicSubgroup F T₀) (ha' : a' ∈ chamber t) (v : A) (hv : v ∈ D) :
      ‖f x (aG a' * v)‖ ≤ B' * Real.sqrt (δ a') * σ (aG a') ^ m := by
    calc
      _ ≤ B * Real.sqrt (δ a') * σ (aG a' * v) ^ m := hB x hx a' ha' v hv
      _ ≤ |B| * Real.sqrt (δ a') * (L * σ (aG a')) ^ m := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
          (pow_le_pow_left₀ (hs _) (hright _ v hv) m) (pow_nonneg (hs _) m)
          (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      _ = B' * Real.sqrt (δ a') * σ (aG a') ^ m := by
        rw [mul_pow]
        dsimp only [B']
        ring
  have hAvg := haverage (f x) (fun u hu => hinv x hx u (rationalImage_le_rationalSubgroup _ hu))
    (fun a' => B' * Real.sqrt (δ a') * σ (aG a') ^ m) hfBound a ha w hw
  have hσ : σ (aG a) ≤ M * σ (aG a * w) := by
    simpa only [mul_inv_cancel_right] using hback (aG a * w) w⁻¹ (Set.inv_mem_inv.mpr hw)
  calc
    _ ≤ B' * Real.sqrt (δ a) * σ (aG a) ^ m := hAvg
    _ ≤ B' * Real.sqrt (δ a) * (M * σ (aG a * w)) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hs _) hσ m)
        (mul_nonneg hB' (Real.sqrt_nonneg _))
    _ = _ := by rw [mul_pow]; ring

end Langlands.Global.StandardParabolicFamily
