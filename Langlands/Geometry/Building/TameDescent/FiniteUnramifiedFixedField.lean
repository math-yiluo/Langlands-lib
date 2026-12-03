import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedValuation

/-! # Finite unramified subfields of the separable inertia fixed field -/

noncomputable section

open IsLocalRing ValuativeRel
open scoped NNReal
open Langlands.LocalGalois Langlands.LocalGalois.Separable

universe u v

namespace Langlands.Geometry.Building

private theorem maximalIdeal_eq_span_of_normalizedValue
    {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation K Γ} {v : Valuation K (WithZero (Multiplicative ℤ))}
    (h : w.IsEquiv v) (π : w.valuationSubring) (hπ : v π = WithZero.exp (-1 : ℤ)) :
    maximalIdeal w.valuationSubring = Ideal.span {π} := by
  have hvπ : v π < 1 := by rw [hπ, WithZero.exp_lt_one_iff]; decide
  have hvπpos : 0 < v π := by rw [hπ]; exact zero_lt_iff.mpr (by simp)
  apply le_antisymm
  · intro x hx
    have hxv := h.lt_one_iff_lt_one.mp ((w.mem_maximalIdeal_iff).mp hx)
    have hle : v x ≤ v π := by
      by_cases hx0 : v x = 0
      · rw [hx0]
        exact hvπpos.le
      rw [hπ, ← WithZero.exp_log hx0, WithZero.exp_le_exp]
      rw [← WithZero.exp_log hx0, WithZero.exp_lt_one_iff] at hxv
      omega
    have hquot : (x : K) / π ∈ w.valuationSubring := by
      apply h.le_one_iff_le_one.mpr
      rw [map_div₀]
      exact (div_le_one₀ hvπpos).mpr hle
    refine Ideal.mem_span_singleton'.mpr ⟨⟨(x : K) / π, hquot⟩, ?_⟩
    exact Subtype.ext (div_mul_cancel₀ _ (v.ne_zero_iff.mp hvπpos.ne'))
  · rw [Ideal.span_singleton_le_iff_mem]
    exact w.mem_maximalIdeal_iff.mpr (h.lt_one_iff_lt_one.mpr hvπ)

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

local instance fixedFieldBaseNormed : NontriviallyNormedField F := localNormedField F
local instance fixedFieldBaseUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance fixedFieldBaseComplete : CompleteSpace F := localNormedField_complete F

private theorem localNormedValuation_isEquiv_normalized :
    (NormedField.valuation (K := F)).IsEquiv (FML.normalizedMultiplicativeValuation F) := by
  intro x y
  change ‖x‖ ≤ ‖y‖ ↔
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) (valuation F x) ≤
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) (valuation F y)
  rw [localNormedField_le,
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.le_iff_le]

/-- Every embedding of a finite extension of ramification index one into the
separable closure lands in the inertia fixed field. -/
theorem IsRamificationIndex.fieldRange_le_inertiaFixedField [FiniteDimensional F l]
    (h : IsRamificationIndex F l 1) (j : l →ₐ[F] SeparableClosure F) :
    j.fieldRange ≤ inertiaFixedField F := by
  let e := j.equivFieldRange
  let : FiniteDimensional F j.fieldRange := e.toLinearEquiv.finiteDimensional
  let w := (FML.normalizedMultiplicativeValuation l).comap e.symm.toRingEquiv.toRingHom
  have hw (x : F) : w (algebraMap F j.fieldRange x) = FML.normalizedMultiplicativeValuation F x := by
    change FML.normalizedMultiplicativeValuation l (e.symm (algebraMap F j.fieldRange x)) = _
    rw [e.symm.commutes, h.normalizedValuation_map]
  have hw' := spectralValuation_isEquiv_normalized w hw
  obtain ⟨π, hπ⟩ := FML.normalizedMultiplicativeValuation_surjective F (WithZero.exp (-1 : ℤ))
  have hbase := localNormedValuation_isEquiv_normalized (F := F)
  let πF : baseIntegers F :=
    ⟨π, hbase.le_one_iff_le_one.mpr (by rw [hπ, WithZero.exp_le_one_iff]; decide)⟩
  let πE := algebraMap (baseIntegers F) (extensionIntegers F j.fieldRange) πF
  have hπE : w πE = WithZero.exp (-1 : ℤ) := (hw π).trans hπ
  apply (finiteUnramifiedMaximality F j.fieldRange).mpr
  refine ⟨?_, ?_⟩
  · rw [maximalIdeal_eq_span_of_normalizedValue hbase πF hπ,
      maximalIdeal_eq_span_of_normalizedValue hw' πE hπE,
      Ideal.map_span, Set.image_singleton]
  · let := localResidue_finite F
    infer_instance

/-- The given embedding of a finite extension of ramification index one, with codomain
restricted to the inertia fixed field. -/
def IsRamificationIndex.inertiaFixedFieldEmbedding [FiniteDimensional F l]
    (h : IsRamificationIndex F l 1) (j : l →ₐ[F] SeparableClosure F) :
    l →ₐ[F] inertiaFixedField F :=
  j.codRestrict (inertiaFixedField F).toSubalgebra fun x =>
    h.fieldRange_le_inertiaFixedField j ⟨x, rfl⟩

section Tower

variable {L : Type v} [Field L] [Algebra F L] [Algebra l L] [IsScalarTower F l L]
  [Algebra.IsAlgebraic F l] [Algebra.IsAlgebraic F L] [Algebra.IsAlgebraic l L]

local instance fixedFieldExtensionNormed : NontriviallyNormedField l := localNormedField l
local instance fixedFieldExtensionUltrametric : IsUltrametricDist l := localNormedField_ultrametric l
local instance fixedFieldExtensionComplete : CompleteSpace l := localNormedField_complete l

/-- The spectral valuations based at `F` and `l` give the same comparisons in an
algebraic tower of ramification index one at the first step. -/
theorem IsRamificationIndex.spectralValuation_isEquiv_tower
    (h : IsRamificationIndex F l 1) : (spectralValuation F L).IsEquiv (spectralValuation l L) := by
  have hF := localNormedValuation_isEquiv_normalized (F := F)
  have hl := localNormedValuation_isEquiv_normalized (F := l)
  let wF := NormedField.valuation (K := F)
  let wl := NormedField.valuation (K := l)
  let : wF.HasExtension wl :=
    ⟨fun x y => by
      change wF x ≤ wF y ↔ wl (algebraMap F l x) ≤ wl (algebraMap F l y)
      rw [hF.le_iff_le, hl.le_iff_le, h.normalizedValuation_map, h.normalizedValuation_map]⟩
  have : IsScalarTower (baseIntegers F) (baseIntegers l) L :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap F L (x : F) = algebraMap l L (algebraMap F l (x : F))
      exact IsScalarTower.algebraMap_apply F l L x
  have hspec := spectralValuation_isEquiv_normalized
    (FML.normalizedMultiplicativeValuation l) h.normalizedValuation_map
  have : Algebra.IsIntegral (baseIntegers F) (baseIntegers l) :=
    ⟨fun x =>
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom (baseIntegers F) (baseIntegers l) l)
        Subtype.val_injective).mp <|
          (integral_iff_mem_spectralIntegers F l x).mpr
            ((hspec.le_one_iff_le_one).mpr ((hl.le_one_iff_le_one).mp x.2))⟩
  apply (Valuation.isEquiv_iff_valuationSubring _ _).mpr
  ext x
  change x ∈ extensionIntegers F L ↔ x ∈ extensionIntegers l L
  rw [← integral_iff_mem_spectralIntegers, ← integral_iff_mem_spectralIntegers]
  exact ⟨fun hx => hx.tower_top, fun hx => isIntegral_trans x hx⟩

end Tower

end Langlands.Geometry.Building
