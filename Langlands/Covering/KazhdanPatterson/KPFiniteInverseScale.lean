import Langlands.Covering.KazhdanPatterson.KPFiniteCompletionTail
import Langlands.Covering.KazhdanPatterson.KPFiniteSelectedLocalIntegral
import Langlands.Covering.KazhdanPatterson.KPFiniteSphericalFactor
import Langlands.LocalField.RingEquivTransport

/-! # The finite inverse scale in the selected Haar coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField hiding FinitePlace
open Langlands.Global hiding NumberFieldPlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain KTheory _root_.MeasureTheory

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

variable {K : Type u} [Field K] [NumberField K]

private local instance (v : FinitePlace K) : ValuativeRel (FiniteCompletion K v) :=
  (CompletionPadic.topologicalData v).valuativeRel

private local instance (v : FinitePlace K) : IsNonarchimedeanLocalField (FiniteCompletion K v) :=
  (CompletionPadic.topologicalData v).localField

private local instance (v : FinitePlace K) : MeasurableSpace (FiniteCompletion K v) := borel _

variable (v : FinitePlace K)

set_option hygiene false

local notation "E" => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)
local notation "F" => FiniteCompletion K v
local notation "T" => CompletionPadic.topologicalData v
local notation "A" => LocalFieldData.ofInstances E
local notation "e" => finitePlaceCompletionRingEquiv v
local notation "et" => finitePlaceCompletionContinuousMulEquiv v
local notation "eu" => Units.mapEquiv (e).toMulEquiv

/-- The two finite completion presentations give the same conductor of the Hecke component. -/
theorem kpFiniteHeckeComponent_conductor (χ : HeckeCharacter K)
    (hχ : Continuous (kpFiniteHeckeComponent v χ)) :
    (A).multiplicativeConductor ⟨kpFiniteHeckeComponent v χ, hχ⟩ =
      (T).multiplicativeConductor (χ.finiteComponent v) := by
  let ξ : @HarmonicAnalysis.Quasicharacter E _ (A).topology :=
    ⟨kpFiniteHeckeComponent v χ, hχ⟩
  have hval (x : E) : (A).discreteValuation x = (T).discreteValuation ((e) x) :=
    (LocalField.normalizedMultiplicativeValuation_map (e) (et).continuous (et).symm.continuous x).symm
  have hmem (k : ℕ) (a : Eˣ) : a ∈ (A).principalUnits k ↔ (eu) a ∈ (T).principalUnits k := by
    rw [LocalFieldData.mem_principalUnits, PadicField.TopologicalData.mem_principalUnits, hval, hval,
      map_sub, map_one]
    rfl
  have htriv (k : ℕ) : (A).MultiplicativeTrivialAt ξ k ↔
      (T).MultiplicativeTrivialAt (χ.finiteComponent v) k := by
    constructor
    · intro h b hb
      obtain ⟨a, rfl⟩ := (eu).surjective b
      exact h a ((hmem k a).mpr hb)
    · intro h a ha
      exact h ((eu) a) ((hmem k a).mp ha)
  exact le_antisymm
    (((A).multiplicativeTrivialAt_iff_conductor_le ξ _).mp
      ((htriv _).mpr ((T).multiplicativeConductor_spec (χ.finiteComponent v))))
    (((T).multiplicativeTrivialAt_iff_conductor_le (χ.finiteComponent v) _).mp
      ((htriv _).mp ((A).multiplicativeConductor_spec ξ)))

/-- The inverse square of the finite conductor scale in selected Haar coordinates. -/
def KPFiniteInverseScaleStatement : Prop :=
  ∀ (n : ℕ) (μ : Measure F) (χ : HeckeCharacter K)
    (hχ : Continuous (kpFiniteHeckeComponent v χ)),
    ((kpIntertwiningConductorScale n
      (kpFiniteSelectedHaar v μ (FML.ringOfIntegers E : Set E)).toReal
      (kpFiniteHeckeComponent v χ) hχ : ℂ) ^ 2)⁻¹ =
      ((μ (v.adicCompletionIntegers K)).toReal : ℂ) ^ 2 * (‖(n : F)‖ : ℂ) /
        ((T).residueCardinality : ℂ) ^ (T).multiplicativeConductor (χ.finiteComponent v)

theorem kpFiniteInverseScale : KPFiniteInverseScaleStatement v := by
  intro n μ χ hχ
  have hq : LocalField.residueCardinality E = (T).residueCardinality :=
    (LocalField.residueCardinality_eq (e) (et).continuous (et).symm.continuous).symm.trans
      (T).general_residueCardinality_eq
  have hn : LocalField.residueNormalizedAbsoluteValue E (n : E) = ‖(n : F)‖ := by
    rw [← LocalField.residueNormalizedAbsoluteValue_map (e) (et).continuous (et).symm.continuous,
      map_natCast, kpFiniteCompletion_residueAbs_eq_norm]
  have hreal :
      (kpIntertwiningConductorScale n
        (kpFiniteSelectedHaar v μ (FML.ringOfIntegers E : Set E)).toReal
        (kpFiniteHeckeComponent v χ) hχ ^ 2)⁻¹ =
        (μ (v.adicCompletionIntegers K)).toReal ^ 2 * ‖(n : F)‖ /
          ((T).residueCardinality : ℝ) ^ (T).multiplicativeConductor (χ.finiteComponent v) := by
    rw [kpIntertwiningConductorScale, kpFiniteSelectedHaar_ringOfIntegers,
      kpFiniteHeckeComponent_conductor, hn]
    rw [hq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (norm_nonneg _),
      Real.sq_sqrt (by positivity), inv_pow]
    simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
    ring
  exact_mod_cast hreal

end Langlands.KazhdanPatterson
