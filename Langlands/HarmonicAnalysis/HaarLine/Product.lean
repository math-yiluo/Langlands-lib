import Langlands.HarmonicAnalysis.HaarLine.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The line of Haar measures of a product

For second countable locally compact groups `H₁` and `H₂`, the product of Haar measures is a
Haar measure on `H₁ × H₂`, and changing the two factors multiplies the product by the
product of the two transition factors. Consequently there is a canonical linear isomorphism
`Mes H₁ ⊗ Mes H₂ ≃ Mes (H₁ × H₂)` sending `vec μ₁ ⊗ vec μ₂` to `vec (μ₁.prod μ₂)` for every
pair of Haar measures, and integration of product tests in the lines is Fubini's theorem.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.HaarLine

open MeasureTheory MeasureTheory.Measure TensorProduct
open scoped CompactlySupported NNReal

universe u₁ u₂

section ProdTest

variable {X : Type u₁} [TopologicalSpace X] {Y : Type u₂} [TopologicalSpace Y]

/-- The product test `(x, y) ↦ f₁ x * f₂ y` of two compactly supported continuous
functions. -/
def prodTest (f₁ : C_c(X, ℂ)) (f₂ : C_c(Y, ℂ)) : C_c(X × Y, ℂ) where
  toFun p := f₁ p.1 * f₂ p.2
  continuous_toFun := (f₁.continuous.comp continuous_fst).mul (f₂.continuous.comp continuous_snd)
  hasCompactSupport' := by
    refine HasCompactSupport.intro'
      (f₁.hasCompactSupport.isCompact.prod f₂.hasCompactSupport.isCompact)
      ((isClosed_tsupport _).prod (isClosed_tsupport _)) ?_
    rintro ⟨a, b⟩ hab
    rw [Set.mem_prod, not_and_or] at hab
    rcases hab with h | h
    · simp [image_eq_zero_of_notMem_tsupport h]
    · simp [image_eq_zero_of_notMem_tsupport h]

@[simp] theorem prodTest_apply (f₁ : C_c(X, ℂ)) (f₂ : C_c(Y, ℂ)) (p : X × Y) :
    prodTest f₁ f₂ p = f₁ p.1 * f₂ p.2 := rfl

/-- Fubini for product tests. -/
theorem integral_prodTest [MeasurableSpace X] [MeasurableSpace Y] (μ₁ : Measure X)
    (μ₂ : Measure Y) [SFinite μ₁] [SFinite μ₂] (f₁ : C_c(X, ℂ)) (f₂ : C_c(Y, ℂ)) :
    ∫ p, prodTest f₁ f₂ p ∂(μ₁.prod μ₂) = (∫ x, f₁ x ∂μ₁) * ∫ y, f₂ y ∂μ₂ :=
  integral_prod_mul (fun x => f₁ x) (fun y => f₂ y)

end ProdTest

/-- A measure that is `c` times a Haar measure `μ` has transition factor `c` to `μ`. -/
theorem haarScalarFactor_eq_of_eq_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ' μ : Measure G) [IsHaarMeasure μ] [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ']
    {c : ℝ≥0} (h : μ' = c • μ) : haarScalarFactor μ' μ = c := by
  subst h
  rw [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one]

variable {H₁ : Type u₁} [Group H₁] [TopologicalSpace H₁] [IsTopologicalGroup H₁]
  [LocallyCompactSpace H₁] [SecondCountableTopology H₁] [MeasurableSpace H₁] [BorelSpace H₁]
  {H₂ : Type u₂} [Group H₂] [TopologicalSpace H₂] [IsTopologicalGroup H₂]
  [LocallyCompactSpace H₂] [SecondCountableTopology H₂] [MeasurableSpace H₂] [BorelSpace H₂]

/-- **Change of Haar measure for product measures**: the transition factor between two
product Haar measures is the product of the transition factors of the factors. -/
theorem haarScalarFactor_prod (μ₁' μ₁ : Measure H₁) (μ₂' μ₂ : Measure H₂) [μ₁.IsHaarMeasure]
    [μ₁'.IsHaarMeasure] [μ₂.IsHaarMeasure] [μ₂'.IsHaarMeasure] :
    haarScalarFactor (μ₁'.prod μ₂') (μ₁.prod μ₂) =
      haarScalarFactor μ₁' μ₁ * haarScalarFactor μ₂' μ₂ := by
  have h : μ₁'.prod μ₂' =
      (haarScalarFactor μ₁' μ₁ * haarScalarFactor μ₂' μ₂) • (μ₁.prod μ₂) := by
    conv_lhs => rw [isMulLeftInvariant_eq_smul μ₁' μ₁, isMulLeftInvariant_eq_smul μ₂' μ₂]
    rw [prod_smul_left, prod_smul_right, smul_smul]
  exact haarScalarFactor_eq_of_eq_smul _ _ h

/-- The product measures of two pairs of Haar measures differ by the product of the
transition factors. -/
theorem prod_eq_smul (μ₁' μ₁ : Measure H₁) (μ₂' μ₂ : Measure H₂) [μ₁.IsHaarMeasure]
    [μ₁'.IsHaarMeasure] [μ₂.IsHaarMeasure] [μ₂'.IsHaarMeasure] :
    μ₁'.prod μ₂' = (haarScalarFactor μ₁' μ₁ * haarScalarFactor μ₂' μ₂) • (μ₁.prod μ₂) := by
  rw [← haarScalarFactor_prod]
  exact isMulLeftInvariant_eq_smul _ _

variable (H₁ H₂)

/-- **The product isomorphism** `Mes H₁ ⊗ Mes H₂ ≃ Mes (H₁ × H₂)`. It is written with the
coordinates of the reference Haar measures `haar`, and `prodLine_tmul_vec` shows that it
sends `vec μ₁ ⊗ vec μ₂` to `vec (μ₁.prod μ₂)` for all Haar measures, so it does not depend on
the reference. -/
def prodLine : Mes H₁ ⊗[ℂ] Mes H₂ ≃ₗ[ℂ] Mes (H₁ × H₂) :=
  ((TensorProduct.congr (coord H₁ (haar : Measure H₁)) (coord H₂ (haar : Measure H₂))).trans
    (TensorProduct.lid ℂ ℂ)).trans
    (coord (H₁ × H₂) ((haar : Measure H₁).prod (haar : Measure H₂))).symm

variable {H₁ H₂}

/-- `prodLine (vec μ₁ ⊗ vec μ₂) = vec (μ₁.prod μ₂)` for all Haar measures `μ₁`, `μ₂`. -/
theorem prodLine_tmul_vec (μ₁ : Measure H₁) (μ₂ : Measure H₂) [μ₁.IsHaarMeasure]
    [μ₂.IsHaarMeasure] :
    prodLine H₁ H₂ (vec H₁ μ₁ ⊗ₜ vec H₂ μ₂) = vec (H₁ × H₂) (μ₁.prod μ₂) := by
  rw [vec_eq_smul (H₁ × H₂) (μ₁.prod μ₂) ((haar : Measure H₁).prod (haar : Measure H₂)),
    haarScalarFactor_prod]
  simp only [prodLine, LinearEquiv.trans_apply, TensorProduct.congr_tmul, TensorProduct.lid_tmul,
    coord_vec, coord_symm_apply, smul_eq_mul]
  push_cast
  rfl

/-- In the coordinates of product Haar measures, `prodLine` is the product of coordinates. -/
theorem coord_prodLine (μ₁ : Measure H₁) (μ₂ : Measure H₂) [μ₁.IsHaarMeasure]
    [μ₂.IsHaarMeasure] (x : Mes H₁ ⊗[ℂ] Mes H₂) :
    coord (H₁ × H₂) (μ₁.prod μ₂) (prodLine H₁ H₂ x) =
      TensorProduct.lid ℂ ℂ (TensorProduct.congr (coord H₁ μ₁) (coord H₂ μ₂) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x₁ x₂ =>
    conv_lhs => rw [← coord_smul_vec_self H₁ μ₁ x₁, ← coord_smul_vec_self H₂ μ₂ x₂]
    rw [TensorProduct.smul_tmul_smul, map_smul, prodLine_tmul_vec, map_smul, coord_vec_self,
      TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul, smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- `prodLine` is the only linear map sending `vec μ₁ ⊗ vec μ₂` to `vec (μ₁.prod μ₂)`, for
one pair of Haar measures. -/
theorem prodLine_unique (μ₁ : Measure H₁) (μ₂ : Measure H₂) [μ₁.IsHaarMeasure]
    [μ₂.IsHaarMeasure] (Φ : Mes H₁ ⊗[ℂ] Mes H₂ →ₗ[ℂ] Mes (H₁ × H₂))
    (hΦ : Φ (vec H₁ μ₁ ⊗ₜ vec H₂ μ₂) = vec (H₁ × H₂) (μ₁.prod μ₂)) :
    Φ = (prodLine H₁ H₂).toLinearMap := by
  refine TensorProduct.ext' fun x₁ x₂ => ?_
  rw [← coord_smul_vec_self H₁ μ₁ x₁, ← coord_smul_vec_self H₂ μ₂ x₂,
    TensorProduct.smul_tmul_smul, map_smul, map_smul, LinearEquiv.coe_coe, prodLine_tmul_vec, hΦ]

/-- **Fubini in the lines**: integrating the product test against `prodLine (x₁ ⊗ x₂)` is the
product of the integrals, for all `x₁ ∈ Mes H₁`, `x₂ ∈ Mes H₂`. -/
theorem integrate_prodTest (f₁ : C_c(H₁, ℂ)) (f₂ : C_c(H₂, ℂ)) (x₁ : Mes H₁) (x₂ : Mes H₂) :
    integrate (H₁ × H₂) (prodTest f₁ f₂ ⊗ₜ prodLine H₁ H₂ (x₁ ⊗ₜ x₂)) =
      integrate H₁ (f₁ ⊗ₜ x₁) * integrate H₂ (f₂ ⊗ₜ x₂) := by
  rw [← coord_smul_vec_self H₁ (haar : Measure H₁) x₁,
    ← coord_smul_vec_self H₂ (haar : Measure H₂) x₂, TensorProduct.smul_tmul_smul, map_smul,
    prodLine_tmul_vec, TensorProduct.tmul_smul, map_smul, TensorProduct.tmul_smul, map_smul,
    TensorProduct.tmul_smul, map_smul, integrate_tmul_vec, integrate_tmul_vec,
    integrate_tmul_vec, integral_prodTest]
  simp only [smul_eq_mul]
  ring

/-- **Change of Haar measure for product integration**: for Haar measures `μᵢ`, `μᵢ'` and
`F ∈ C_c(H₁ × H₂, ℂ)`, `∫ F d(μ₁' × μ₂') = c(μ₁', μ₁) c(μ₂', μ₂) ∫ F d(μ₁ × μ₂)`. -/
theorem integral_prod_haar_change (μ₁' μ₁ : Measure H₁) (μ₂' μ₂ : Measure H₂)
    [μ₁.IsHaarMeasure] [μ₁'.IsHaarMeasure] [μ₂.IsHaarMeasure] [μ₂'.IsHaarMeasure]
    (F : C_c(H₁ × H₂, ℂ)) :
    ∫ p, F p ∂(μ₁'.prod μ₂') =
      ((haarScalarFactor μ₁' μ₁ : ℂ) * haarScalarFactor μ₂' μ₂) * ∫ p, F p ∂(μ₁.prod μ₂) := by
  rw [integral_eq_haarScalarFactor_mul (μ₁'.prod μ₂') (μ₁.prod μ₂) F, haarScalarFactor_prod]
  push_cast
  rfl

end Langlands.HarmonicAnalysis.HaarLine
