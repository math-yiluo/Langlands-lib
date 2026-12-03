import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.LocalField.ResidueNormalization
import Langlands.Galois.Local.SeparableUnramifiedProof

/-! # Valuations along a finite unramified extension -/

noncomputable section

open Filter IsLocalRing ValuativeRel
open scoped NNReal Topology
open Langlands.LocalGalois

universe u v

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

/-- Ramification index one gives exact agreement of the normalized multiplicative valuations. -/
theorem IsRamificationIndex.normalizedValuation_map (h : IsRamificationIndex F l 1) (x : F) :
    FML.normalizedMultiplicativeValuation l (algebraMap F l x) =
      FML.normalizedMultiplicativeValuation F x := by
  by_cases hx : x = 0
  · simp [hx]
  let t := Units.mk0 x hx
  have hOrder := h t
  rw [Nat.cast_one, one_mul, ← IntegerValuation.order_normalized,
    ← IntegerValuation.order_normalized] at hOrder
  unfold IntegerValuation.order at hOrder
  rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd] at hOrder
  have hLog : WithZero.log (FML.normalizedMultiplicativeValuation l (algebraMap F l x)) =
      WithZero.log (FML.normalizedMultiplicativeValuation F x) := by
    apply neg_injective
    exact_mod_cast hOrder
  have hF := (FML.normalizedMultiplicativeValuation F).ne_zero_iff.mpr hx
  have hl := (FML.normalizedMultiplicativeValuation l).ne_zero_iff.mpr
    ((map_ne_zero (algebraMap F l)).mpr hx)
  rw [← WithZero.exp_log hl, hLog, WithZero.exp_log hF]

/-- The field inclusion for ramification index one is continuous in the supplied topologies. -/
theorem IsRamificationIndex.continuous_algebraMap (h : IsRamificationIndex F l 1) :
    Continuous (algebraMap F l) := by
  apply continuous_of_tendsto_nhds_zero (algebraMap F l)
  refine ((IsValuativeTopology.hasBasis_nhds_zero' F).tendsto_iff
    (IsValuativeTopology.hasBasis_nhds_zero' l)).2 ?_
  intro γ hγ
  let eF := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let el := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt l
  let γF := eF.symm (el γ)
  have hγF : γF ≠ 0 := by
    simpa [γF] using hγ
  refine ⟨γF, hγF, fun x hx => ?_⟩
  change valuation l (algebraMap F l x) < γ
  apply (el.strictMono.lt_iff_lt).mp
  change FML.normalizedMultiplicativeValuation l (algebraMap F l x) < el γ
  rw [h.normalizedValuation_map]
  change eF (valuation F x) < el γ
  simpa only [γF, OrderMonoidIso.apply_symm_apply] using eF.strictMono hx

private local instance baseNormedField : NontriviallyNormedField F := localNormedField F
local instance baseUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance baseComplete : CompleteSpace F := localNormedField_complete F

private def normalizedValuationEmbedding (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    WithZero (Multiplicative ℤ) →*₀o ℝ≥0 := by
  let v := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  let r := (IsRankLeOne.nonempty (R := F)).some
  exact ⟨r.emb.comp v.symm.toMonoidWithZeroHom,
    r.strictMono.monotone.comp v.symm.strictMono.monotone⟩

private theorem normalizedValuationEmbedding_strictMono :
    StrictMono (normalizedValuationEmbedding F) :=
  (IsRankLeOne.nonempty (R := F)).some.strictMono.comp
    (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).symm.strictMono

section Spectral

variable {L : Type v} [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]

/-- The spectral valuation is the given integer-valued valuation in the real scale of the
base, provided the latter valuation extends the normalized base valuation exactly. -/
private theorem spectralValuation_eq_mapped_normalized
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (h : ∀ x : F, v (algebraMap F L x) = FML.normalizedMultiplicativeValuation F x) :
    spectralValuation F L = v.map (normalizedValuationEmbedding F) := by
  let w := v.map (normalizedValuationEmbedding F)
  let : w.RankLeOne :=
    ⟨MonoidWithZeroHom.ValueGroup₀.embedding,
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono⟩
  have hw (y : L) : w.absoluteValue y = (w y : ℝ) :=
    congrArg NNReal.toReal (w.embedding_restrict y)
  have hwF (x : F) : w.absoluteValue (algebraMap F L x) = ‖x‖ := by
    rw [hw]
    change (normalizedValuationEmbedding F (v (algebraMap F L x)) : ℝ) = ‖x‖
    rw [h]
    change ((IsRankLeOne.nonempty (R := F)).some.emb
      ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).symm
        (FML.normalizedMultiplicativeValuation F x)) : ℝ) =
      ((IsRankLeOne.nonempty (R := F)).some.emb
        (MonoidWithZeroHom.ValueGroup₀.embedding ((valuation F).restrict x)) : ℝ)
    rw [(valuation F).embedding_restrict]
    change (((IsRankLeOne.nonempty (R := F)).some.emb)
      ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).symm
        ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) (valuation F x))) : ℝ) = _
    rw [OrderMonoidIso.symm_apply_apply]
  apply Valuation.ext
  intro y
  apply NNReal.eq
  exact (spectralNorm_unique_field_norm_ext hwF y).symm.trans (hw y)

/-- The integer normalization and the spectral valuation give the same comparisons. -/
theorem spectralValuation_isEquiv_normalized
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (h : ∀ x : F, v (algebraMap F L x) = FML.normalizedMultiplicativeValuation F x) :
    (spectralValuation F L).IsEquiv v := by
  rw [spectralValuation_eq_mapped_normalized v h]
  exact v.isEquiv_map_self_of_strictMono _
    (normalizedValuationEmbedding_strictMono (F := F)).injective

end Spectral

end Langlands.Geometry.Building
