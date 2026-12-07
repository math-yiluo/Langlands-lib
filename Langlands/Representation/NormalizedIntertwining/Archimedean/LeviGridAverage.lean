import Langlands.Representation.NormalizedIntertwining.Archimedean.DistributionTransformLinear

/-!
# Grid averages over the compact Levi

For finite sets `S_i ⊆ GL_{N_i}(F)` of the blocks of a shape, functions `ẽ_{i,x}` on
`GL_{N_i}(F)` and a measure on `K_M = ∏_i K_{N_i}`, the grid average of a function `ψ` on the block
Levi is `m ↦ ∫_{K_M} ∑_{p ∈ ∏_i S_i} ψ(p k⁻¹) ∏_i ẽ_{i,p_i}(m_i k_i) dk`. This module proves its
equivariance under `K_M`, its covariance under the Borel subgroups of the blocks, its expansion as
a finite sum of products, and the identity that inverts it blockwise. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

variable (B) in
/-- The point `(k_i)_i` of the block Levi of an element of `K_M = ∏_i K_{N_i}`. -/
def compactLeviPoint (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) : B.Levi F :=
  fun i => (k i : Langlands.GeneralLinear (B.size i) F)

theorem compactLeviPoint_mul (k k' : ∀ i : Fin B.length, unitaryCompact F (B.size i)) :
    compactLeviPoint B (k * k') = compactLeviPoint B k * compactLeviPoint B k' :=
  rfl

theorem continuous_compactLeviPoint :
    Continuous (compactLeviPoint (F := F) B) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

variable (S : ∀ i : Fin B.length, Finset (Langlands.GeneralLinear (B.size i) F))
  (et : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →
    Langlands.GeneralLinear (B.size i) F → ℂ)

/-- The integrand `k ↦ ∑_{p ∈ ∏_i S_i} ψ(p k⁻¹) ∏_i ẽ_{i,p_i}(m_i k_i)` of the grid average. -/
def gridIntegrand (ψ : B.Levi F → ℂ) (m : B.Levi F)
    (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) : ℂ :=
  ∑ p ∈ Fintype.piFinset S, ψ (p * (compactLeviPoint B k)⁻¹) *
    ∏ i, et i (p i) (m i * (k i : Langlands.GeneralLinear (B.size i) F))

variable [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)]
  (μK : Measure (∀ i : Fin B.length, unitaryCompact F (B.size i)))

/-- The grid average `m ↦ ∫_{K_M} ∑_{p ∈ ∏_i S_i} ψ(p k⁻¹) ∏_i ẽ_{i,p_i}(m_i k_i) dk`. -/
def gridAverage (ψ : B.Levi F → ℂ) (m : B.Levi F) : ℂ :=
  ∫ k, gridIntegrand S et ψ m k ∂μK

/-! ### Equivariance and covariance -/

/-- Right translation of `ψ` by a point of `K_M` right translates the grid average. -/
theorem gridAverage_mul_compact [MeasurableMul (∀ i : Fin B.length, unitaryCompact F (B.size i))]
    [μK.IsMulLeftInvariant] (ψ : B.Levi F → ℂ)
    (k₀ : ∀ i : Fin B.length, unitaryCompact F (B.size i)) (m : B.Levi F) :
    gridAverage S et μK (fun x => ψ (x * compactLeviPoint B k₀)) m =
      gridAverage S et μK ψ (m * compactLeviPoint B k₀) := by
  unfold gridAverage
  rw [← integral_mul_left_eq_self _ k₀]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [gridIntegrand]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · congr 1
    rw [compactLeviPoint_mul]
    group
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    change m i * ((k₀ i : Langlands.GeneralLinear (B.size i) F) *
      (k i : Langlands.GeneralLinear (B.size i) F)) = m i * (k₀ i : _) * (k i : _)
    rw [mul_assoc]

/-- If every `ẽ_{i,x}` lies in the principal series of the characters `χ i`, left multiplication
of the argument of the grid average by an element of the Borel subgroups of the blocks multiplies
it by the product of the principal-series characters. -/
theorem gridAverage_diagonal_unipotent_mul (χ : Fin B.length → ℕ → Fˣ → ℂ)
    (het : ∀ i x, et i x ∈ principalSeries F (B.size i) (χ i)) (ψ : B.Levi F → ℂ)
    (a : ∀ i, Fin (B.size i) → Fˣ) (u : ∀ i, upperUnipotent (B.size i) F) (m : B.Levi F) :
    gridAverage S et μK ψ
        (fun i => (Iwasawa.diagonalUnits (a i) : Langlands.GeneralLinear (B.size i) F) *
          (u i : Langlands.GeneralLinear (B.size i) F) * m i) =
      (∏ i, principalSeriesCharacter F (B.size i) (χ i) (a i)) * gridAverage S et μK ψ m := by
  unfold gridAverage
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  simp only [gridIntegrand, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : ∀ i, et i (p i) ((Iwasawa.diagonalUnits (a i) : Langlands.GeneralLinear (B.size i) F) *
      (u i : Langlands.GeneralLinear (B.size i) F) * m i *
        (k i : Langlands.GeneralLinear (B.size i) F)) =
      principalSeriesCharacter F (B.size i) (χ i) (a i) *
        et i (p i) (m i * (k i : Langlands.GeneralLinear (B.size i) F)) := by
    intro i
    rw [mul_assoc _ (m i)]
    exact (het i (p i)).2 (a i) (u i) _
  simp only [h, Finset.prod_mul_distrib]
  ring

/-! ### Linearity -/

omit [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] in
theorem gridIntegrand_add (ψ₁ ψ₂ : B.Levi F → ℂ) (m : B.Levi F)
    (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) :
    gridIntegrand S et (ψ₁ + ψ₂) m k = gridIntegrand S et ψ₁ m k + gridIntegrand S et ψ₂ m k := by
  simp only [gridIntegrand, Pi.add_apply, add_mul, Finset.sum_add_distrib]

omit [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] in
theorem gridIntegrand_smul (a : ℂ) (ψ : B.Levi F → ℂ) (m : B.Levi F)
    (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) :
    gridIntegrand S et (a • ψ) m k = a * gridIntegrand S et ψ m k := by
  simp only [gridIntegrand, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem gridAverage_add {ψ₁ ψ₂ : B.Levi F → ℂ} (m : B.Levi F)
    (h₁ : Integrable (gridIntegrand S et ψ₁ m) μK) (h₂ : Integrable (gridIntegrand S et ψ₂ m) μK) :
    gridAverage S et μK (ψ₁ + ψ₂) m = gridAverage S et μK ψ₁ m + gridAverage S et μK ψ₂ m := by
  unfold gridAverage
  simp only [gridIntegrand_add]
  exact integral_add h₁ h₂

theorem gridAverage_smul (a : ℂ) (ψ : B.Levi F → ℂ) (m : B.Levi F) :
    gridAverage S et μK (a • ψ) m = a * gridAverage S et μK ψ m := by
  unfold gridAverage
  simp only [gridIntegrand_smul]
  exact integral_const_mul a _

/-! ### Expansion as a finite sum of products -/

omit [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] in
/-- The finite expansion of the products in the integrand, given interpolation formulas
`ẽ_{i,x}(y k) = ∑_{z ∈ S'_i} ẽ_{i,x}(z k) ε_{i,z}(y)` for the right translates by `K_{N_i}`. -/
theorem gridIntegrand_eq_sum (S' : ∀ i : Fin B.length, Finset (Langlands.GeneralLinear (B.size i) F))
    (ε : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →
      Langlands.GeneralLinear (B.size i) F → ℂ)
    (hexp : ∀ i, ∀ x ∈ S i, ∀ (k : unitaryCompact F (B.size i)) y,
      et i x (y * (k : Langlands.GeneralLinear (B.size i) F)) =
        ∑ z ∈ S' i, et i x (z * (k : Langlands.GeneralLinear (B.size i) F)) * ε i z y)
    (ψ : B.Levi F → ℂ) (m : B.Levi F) (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) :
    gridIntegrand S et ψ m k =
      ∑ q ∈ Fintype.piFinset S', gridIntegrand S et ψ q k * ∏ i, ε i (q i) (m i) := by
  classical
  simp only [gridIntegrand, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Fintype.mem_piFinset.mp hp
  simp only [fun i => hexp i (p i) (hp' i) (k i) (m i)]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

/-- The grid average is a finite sum of products of the interpolating functions `ε_{i,z}`, with
coefficients its values at the grid points `q ∈ ∏_i S'_i`. -/
theorem gridAverage_eq_sum (S' : ∀ i : Fin B.length, Finset (Langlands.GeneralLinear (B.size i) F))
    (ε : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →
      Langlands.GeneralLinear (B.size i) F → ℂ)
    (hexp : ∀ i, ∀ x ∈ S i, ∀ (k : unitaryCompact F (B.size i)) y,
      et i x (y * (k : Langlands.GeneralLinear (B.size i) F)) =
        ∑ z ∈ S' i, et i x (z * (k : Langlands.GeneralLinear (B.size i) F)) * ε i z y)
    (ψ : B.Levi F → ℂ) (hI : ∀ m, Integrable (gridIntegrand S et ψ m) μK) (m : B.Levi F) :
    gridAverage S et μK ψ m =
      ∑ q ∈ Fintype.piFinset S', gridAverage S et μK ψ q * ∏ i, ε i (q i) (m i) := by
  unfold gridAverage
  simp only [gridIntegrand_eq_sum S et S' ε hexp ψ m]
  rw [integral_finsetSum _ fun q _ => (hI q).mul_const _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_mul_const]

/-! ### Inversion -/

/-- Blockwise inversion of the grid average. Suppose that the values `Tε_{i,z}` satisfy
`∑_{z ∈ S'_i} ẽ_{i,x}(z k) Tε_{i,z}(y) = e_{i,x}(y k)` (in the application `Tε_{i,z}` is the
transform of `ε_{i,z}` and `e_{i,x}` the transform of `ẽ_{i,x}`), and that the functions
`y ↦ ψ(y k⁻¹)` are interpolated on the grid `∏_i S_i` by the functions `e_{i,x}`. Then for a
probability measure the products of the `Tε_{i,z}` with the values of the grid average at the
points of `∏_i S'_i` as coefficients sum to `ψ`. -/
theorem sum_gridAverage_mul_eq [IsProbabilityMeasure μK]
    (S' : ∀ i : Fin B.length, Finset (Langlands.GeneralLinear (B.size i) F))
    (e Tε : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F →
      Langlands.GeneralLinear (B.size i) F → ℂ)
    (hT : ∀ i, ∀ x ∈ S i, ∀ (k : unitaryCompact F (B.size i)) y,
      ∑ z ∈ S' i, et i x (z * (k : Langlands.GeneralLinear (B.size i) F)) * Tε i z y =
        e i x (y * (k : Langlands.GeneralLinear (B.size i) F)))
    (ψ : B.Levi F → ℂ)
    (hψ : ∀ (k : ∀ i : Fin B.length, unitaryCompact F (B.size i)) (y : B.Levi F),
      ψ (y * (compactLeviPoint B k)⁻¹) =
        ∑ p ∈ Fintype.piFinset S, ψ (p * (compactLeviPoint B k)⁻¹) * ∏ i, e i (p i) (y i))
    (hI : ∀ m, Integrable (gridIntegrand S et ψ m) μK) (m : B.Levi F) :
    ∑ q ∈ Fintype.piFinset S', gridAverage S et μK ψ q * ∏ i, Tε i (q i) (m i) = ψ m := by
  classical
  unfold gridAverage
  have hpt : ∀ k : ∀ i : Fin B.length, unitaryCompact F (B.size i),
      ∑ q ∈ Fintype.piFinset S', gridIntegrand S et ψ q k * ∏ i, Tε i (q i) (m i) = ψ m := by
    intro k
    have h1 := hψ k (m * compactLeviPoint B k)
    rw [mul_inv_cancel_right] at h1
    rw [h1]
    simp only [gridIntegrand, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Fintype.mem_piFinset.mp hp
    have h2 : ∀ i, e i (p i) ((m * compactLeviPoint B k) i) =
        ∑ z ∈ S' i, et i (p i) (z * (k i : Langlands.GeneralLinear (B.size i) F)) *
          Tε i z (m i) := fun i => (hT i (p i) (hp' i) (k i) (m i)).symm
    simp only [h2]
    rw [Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have h3 : ∑ q ∈ Fintype.piFinset S',
      (∫ k, gridIntegrand S et ψ q k ∂μK) * ∏ i, Tε i (q i) (m i) =
      ∫ k, ∑ q ∈ Fintype.piFinset S', gridIntegrand S et ψ q k * ∏ i, Tε i (q i) (m i) ∂μK := by
    rw [integral_finsetSum _ fun q _ => (hI q).mul_const _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_mul_const]
  rw [h3]
  simp only [hpt]
  simp

/-! ### Integrability -/

omit [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] in
/-- For continuous `ψ` and `ẽ_{i,x}` the integrand of the grid average is continuous. -/
theorem continuous_gridIntegrand {ψ : B.Levi F → ℂ} (hψ : Continuous ψ)
    (het : ∀ i x, Continuous (et i x)) (m : B.Levi F) :
    Continuous (gridIntegrand S et ψ m) := by
  refine continuous_finsetSum _ fun p _ => ?_
  refine (hψ.comp (continuous_const.mul (continuous_compactLeviPoint.inv))).mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact (het i (p i)).comp (continuous_const.mul
    (continuous_subtype_val.comp (continuous_apply i)))

/-- For continuous `ψ` and `ẽ_{i,x}` and a finite measure on `K_M`, the integrand of the grid
average is integrable. -/
theorem integrable_gridIntegrand [∀ n : ℕ, BorelSpace (unitaryCompact F n)] [IsFiniteMeasure μK]
    {ψ : B.Levi F → ℂ} (hψ : Continuous ψ) (het : ∀ i x, Continuous (et i x)) (m : B.Levi F) :
    Integrable (gridIntegrand S et ψ m) μK := by
  have := fun n => compactSpace_unitaryCompact (F := F) n
  have := fun n => secondCountableTopology_unitaryCompact (F := F) n
  exact (continuous_gridIntegrand S et hψ het m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Langlands.NormalizedIntertwining.Archimedean
