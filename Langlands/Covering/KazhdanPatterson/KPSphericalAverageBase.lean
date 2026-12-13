import Langlands.Group.GL.IntegralCongruenceElimination
import Langlands.Covering.KazhdanPatterson.KPSphericalPermutationAverage

/-! # The value of the spherical congruence average at the identity -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.IntegralReduction
  GeneralLinear.TorusConjugateIntegral Conductor Multiplicative

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (b : SphericalDominantExponents m)

local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "K" => integralSubgroup O m
local notation "P" => MonoidHom.ker (reduction O m)

variable (ω : Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ) (hω : ω (ofAdd 1) = M.χ M.tC)

include hω in
theorem cartanValue_one : M.cartanValue b ω 1 = (ω (ofAdd b.val) : ℂ) / M.cartanFactor b := by
  have ht := M.sphericalVector_apply ω hω 1 (ofAdd b.val) 1 1
  simp only [map_one, one_mul, mul_one] at ht
  rw [cartanValue, map_one, one_mul, ht]

include hω in
theorem congruenceAverage_one (U : Subgroup K) [U.FiniteIndex] :
    M.congruenceAverage b ω U 1 = (ω (ofAdd b.val) : ℂ) / M.cartanFactor b := by
  refine (sphericalFiniteAverage.congr P U ?_).trans (sphericalFiniteAverage.const P U _)
  intro p hp
  change M.cartanValue b ω (p * 1) = _
  obtain ⟨u, l, hu, hl, he⟩ := exists_upper_lower_of_reduction_one p hp
  rw [mul_one, he, M.cartanValue_upper b ω hω u hu, ← one_mul l,
    M.cartanValue_lower b ω hω 1 l hl, M.cartanValue_one b ω hω]

end Langlands.KazhdanPatterson.CoverSphericalModel
