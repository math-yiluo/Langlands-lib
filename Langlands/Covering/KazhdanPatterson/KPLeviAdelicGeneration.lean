import Langlands.Covering.KazhdanPatterson.KPLeviCentralizerProduct
import Langlands.Covering.KazhdanPatterson.KPLeviScalarLevels
import Langlands.Covering.KazhdanPatterson.KPLeviAutomorphicMeasure

/-! # Generating the adelic covered Levi by the power blocks and their centralizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic PowerAdaptedSection
open NormalizedTwoCocycle.Extension (inl)
open private power_remainder from Langlands.Covering.KazhdanPatterson.KPLeviScalarLevels
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "V" => coveredLevi P B
local notation "G" => coveredBlock P B
local notation "N" => coveredBlockPowerSubgroup P B n
local notation "κ" => coveredLeviCoefficient P B (inl C.datum.cocycle) (kpNumberFieldAdelicProjection_inl C.datum)

/-- The determinant-power product enlarged by its centralizer in the adelic Levi. -/
def enlargedPowerProduct : (Subgroup.centralizer (Set.range (C.powerBlockProduct B))) ×
    (∀ i, (N) i) →* V := blockCentralizerProduct (C.powerBlockProduct B)

theorem scalar_mem_enlargedPowerProduct (hr : 0 < r) (i : Fin B.length)
    (z : blockScalarPreimage (coveredBlockProjection P B i)) :
    z.val.val ∈ (C.enlargedPowerProduct B).range := by
  let := C.topology
  let := C.datum.adelicTopology
  apply blockCentralizerProduct.mem_of_commute
  intro l y
  rw [powerBlockProduct_mulSingle]
  by_cases hl : l = i
  · subst l
    exact (C.blockScalar_commute_power B hr i z y).map ((G) i).subtype
  · exact (kpAdelicBlockCommutation.2 K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff
      B l i hl y.val y.property z.val).symm

/-- Correct the determinant by a scalar lift belonging to the centralizer. -/
theorem block_mem_enlargedPowerProduct (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c)
    (i : Fin B.length) (g : (G) i) : g.val ∈ (C.enlargedPowerProduct B).range := by
  let π := coveredBlockProjection P B i
  let b := blockScalarCorrection n (B.size i) (determinant (π g))
  obtain ⟨z,hz⟩ := C.surjective_coveredBlockProjection B i (scalar b)
  have hpow : z⁻¹ * g ∈ (N) i :=
    power_remainder (p := π) (IsKPLeviPowerMap.coprime (B := B) h1 i) g z 1
      (by simpa only [one_pow, inv_one, mul_one] using hz)
  have hmem := blockCentralizerProduct.mem_single (C.powerBlockProduct B) i ⟨_,hpow⟩
  rw [powerBlockProduct_mulSingle] at hmem
  have hs := C.scalar_mem_enlargedPowerProduct B hr i ⟨z,b,hz.symm⟩
  have hx := (C.enlargedPowerProduct B).range.mul_mem hs hmem
  change z.val * (z.val⁻¹ * g.val) ∈ _ at hx
  rwa [mul_inv_cancel_left] at hx

/-- Every Levi element is an ordered product of lifted blocks up to a
central coefficient, so lies in the enlarged product. -/
theorem surjective_enlargedPowerProduct (hr : 0 < r) (h1 : KPMezoAssumptionOne n r c) :
    Function.Surjective (C.enlargedPowerProduct B) := by
  intro m
  let φ := coveredLeviCoordinates P B
  choose u hu using fun i => C.surjective_coveredBlockProjection B i (φ m i)
  let x := blockOrderedProduct (fun i => (u i).val)
  have hx : x ∈ (C.enlargedPowerProduct B).range :=
    blockOrderedProduct_mem fun i => C.block_mem_enlargedPowerProduct B hr h1 i (u i)
  have he : φ x = φ m := by
    unfold x
    rw [map_blockOrderedProduct]
    exact (show blockOrderedProduct (fun i => φ (u i).val) = _ by
      simp only [φ, coveredLeviCoordinates_coveredBlock, hu, blockOrderedProduct_single])
  obtain ⟨a,ha⟩ := C.exists_coefficient_of_coveredLeviCoordinates_eq_one B (x⁻¹ * m)
    (show φ (x⁻¹ * m) = 1 by rw [map_mul, map_inv, he, inv_mul_cancel])
  have hκ : (κ) a ∈ (C.enlargedPowerProduct B).range := by
    apply blockCentralizerProduct.mem_of_commute
    intro i y
    exact Subtype.ext (Subgroup.mem_center_iff.mp (C.datum.cocycle.inl_mem_center a) _).symm
  rw [ha] at hκ
  have hm := (C.enlargedPowerProduct B).range.mul_mem hx hκ
  rw [mul_inv_cancel_left] at hm
  exact hm

end Langlands.KazhdanPatterson.KPTraceCoverData
