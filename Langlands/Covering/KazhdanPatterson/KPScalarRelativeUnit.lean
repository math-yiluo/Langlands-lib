import Langlands.Covering.KazhdanPatterson.KPRelativeUnitComparison
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerDiscriminant

/-! # The relative unit comparison for a scalar torsion part -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open BaseChange LocalField MeasureTheory
open scoped Classical

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

/-- Multiplication by a central element of the testing subgroup preserves the unit orbital
integrand at every point. -/
theorem RelativeUnitComparison.central {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] (J : Subgroup M) {s : M} (hs : s ∈ J)
    (hc : ∀ x : M, Commute s x) (u : M) (a : ℂ) :
    RelativeUnitComparison J (s * u) u 1 a a := by
  intro C _ _ _ ν _ _
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro q
  have he (x : M) : x⁻¹ * (s * u) * x ∈ J ↔ x⁻¹ * u * x ∈ J := by
    rw [← mul_assoc x⁻¹, (hc x⁻¹).symm.eq, mul_assoc s, mul_assoc s, J.mul_mem_cancel_left hs]
  simp only [he, MonoidHom.one_apply, Units.val_one, one_mul]

/-- The normalized comparison for a scalar times a matrix with coprime powers tending to one. -/
def KPScalarRelativeUnit (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) : Prop :=
  ∀ (J : Subgroup (GeneralLinear r F)) (z : Fˣ) (u : GeneralLinear r F),
    scalar z ∈ J → residueNormalizedAbsoluteValue F (n : F) = 1 →
    HasCoprimePowersTendingToOne n u → JacquetLanglands.IsRegularSemisimple ((scalar z * u) ^ n) →
    RelativeUnitComparison J (scalar z * u) u 1
      (kpWeylDiscriminantFactor ((scalar z * u) ^ n)) (kpWeylDiscriminantFactor (scalar z * u))

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The two Weyl factors agree by scalar invariance and coprime powering. -/
theorem kpScalarRelativeUnit : KPScalarRelativeUnit F r n := by
  intro J z u hz hn hu hreg
  have hc : ∀ x : GeneralLinear r F, Commute (scalar z) x :=
    fun x => Matrix.GeneralLinearGroup.scalar_commute z x
  have hp : (scalar z * u) ^ n = scalar (z ^ n) * u ^ n := by rw [(hc u).mul_pow, map_pow]
  rw [hp] at hreg ⊢
  have hru : JacquetLanglands.IsRegularSemisimple (u ^ n) := by
    simpa only [map_inv, inv_mul_cancel_left] using isRegularSemisimple_scalar_mul hreg (z ^ n)⁻¹
  have hΔ (a : Fˣ) (x : GeneralLinear r F) :
      kpWeylDiscriminantFactor (scalar a * x) = kpWeylDiscriminantFactor x := by
    rw [kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]; rfl
  rw [hΔ, hΔ, kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime u hn hu hru]
  exact RelativeUnitComparison.central J hz hc u _

end Langlands.KazhdanPatterson
