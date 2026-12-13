import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerProductInputs
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceHeightProduct
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Global.ArchimedeanPlaceRootFactors
import Langlands.Covering.GenuineBorelFlatTorusLaw
import Langlands.Representation.Archimedean.PrincipalSeriesAdmissible

/-! # The root-line twist of a complex factor in rank two -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.Archimedean
open Langlands.Covering.GenuineAutomorphic PrimitiveAdelicHeight
open Langlands.GeneralLinear (upperUnipotent)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]

local notation "P[" w "]" => ArchimedeanPlaceModel.ofIsComplex (IsTotallyComplex.isComplex w)
local notation "E[" w "]" => kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex w) 2
local notation "G" => Langlands.GeneralLinear 2 ℂ
local notation "Place" => NumberField.InfinitePlace K

private theorem full_complexUnitIdele (w : Place) (a : ℂˣ) :
    ((IdeleAbsoluteValue.full K (P[w].unitIdele a) : NNReal) : ℝ) = ‖(a : ℂ)‖ ^ 2 := by
  let P := P[w]
  change ((IdeleAbsoluteValue.full K (infiniteIdeleInclusion K P.place
    (Units.map P.ringEquiv.symm.toMonoidHom a)) : NNReal) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion]
  change ‖P.ringEquiv.symm (a : ℂ)‖ ^ w.mult = _
  rw [(IsTotallyComplex.isComplex w).mult_eq_two, ← P.norm_ringEquiv,
    RingEquiv.apply_symm_apply]

/-- On one complex factor the trace-zero twist uses the squared complex norm. -/
theorem borelIwasawaHeightCharacter_complex_rankTwo (w : Place) (d : Fin 2 → ℂˣ)
    (u : upperUnipotent 2 ℂ) {κ : G} (hκ : κ ∈ unitaryCompact ℂ 2) (z : ℂ) :
    borelIwasawaHeightCharacter (z • kpRankTwoRootDirection)
      (P[w].inclusion 2 (diagonalUnits d * (u : G) * κ)) =
      ((‖(d 0 : ℂ) / (d 1 : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ (z / 2) := by
  let P := P[w]
  have hk : IsBorelIwasawaDiagonal (P.inclusion 2 κ) 1 := by
    refine ⟨1, _, ⟨(one_mul _).symm, one_mem _, P.inclusion_mem_standardCompact hκ⟩, ?_⟩
    intro i
    simp
  have hd : diagonalUnits d = diagonalMatrixUnits ℂ d := by
    apply Units.ext
    rfl
  have h : IsBorelIwasawaDiagonal (P.inclusion 2 (diagonalUnits d * (u : G) * κ))
      (fun i => P.unitIdele (d i)) := by
    rw [hd, mul_assoc, map_mul, map_mul, P.inclusion_diagonalMatrixUnits]
    simpa only [mul_one] using (hk.unipotent_mul (P.inclusion_mem_upperUnipotent u.property)).diagonal_mul
      (fun i => P.unitIdele (d i))
  have hpos (i : Fin 2) : 0 < ‖(d i : ℂ)‖ ^ 2 := pow_pos (norm_pos_iff.mpr (d i).ne_zero) _
  have hdiv := div_pos (hpos 0) (hpos 1)
  rw [borelIwasawaHeightCharacter, Fin.sum_univ_two, h.iwasawaNorm_eq, h.iwasawaNorm_eq,
    full_complexUnitIdele, full_complexUnitIdele, norm_div, div_pow,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hdiv.ne'), ← Complex.ofReal_log hdiv.le,
    Real.log_div (hpos 0).ne' (hpos 1).ne', Complex.ofReal_sub]
  congr 1
  simp [kpRankTwoRootDirection]
  ring

variable {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)

include hj in
set_option maxHeartbeats 800000 in
theorem kpGenuineExtension_rankTwo_eq_height_mul (ε : rootsOfUnity n K →* ℂˣ)
    (w : Place) {k : Fin 2 → ℤ} {F : (Fin 2 → ℂ) → G → ℂ} (hF : IsKPComplexFlatFamily k F)
    (s : Fin 2 → ℂ) (z : ℂ) (x : (D.localCocycle (.inr w)).Extension) :
    kpGenuineExtension _ (j w) E[w] ε (F (s + z • kpRankTwoRootDirection)) x =
      kpLocalHeightCharacter D (z • kpRankTwoRootDirection) (.inr w) x *
        kpGenuineExtension _ (j w) E[w] ε (F s) x := by
  obtain ⟨a, y, rfl⟩ := exists_eq_inl_mul_splitting (j := j w) (hj w).2 x
  obtain ⟨d, u, κ, hκ, rfl⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact y
  rw [kpGenuineExtension_inl_mul_splitting ε (hj w).2,
    kpGenuineExtension_inl_mul_splitting ε (hj w).2, kpLocalHeightCharacter,
    map_mul, RestrictedProductCocycleData.localEmbedding_inl, map_mul,
    kpNumberFieldAdelicProjection_inl, one_mul, hj.rankTwo_projection D,
    borelIwasawaHeightCharacter_complex_rankTwo w d u hκ, (hF.1 _).2 d u κ, (hF.1 s).2 d u κ,
    hF.2 _ s κ hκ, principalSeriesCharacter_kpRankTwoRootDirection]
  ring

end Langlands.KazhdanPatterson
