import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentZetaInvariants
import Langlands.HarmonicAnalysis.HaarAbsoluteValueComparison
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The multiplicative Haar measure of a simple-algebra zeta integral -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.CentralSimple Langlands.LocalField
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal NNReal Pointwise

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {B : Type u} [Ring B] [Algebra F B] [FiniteDimensional F B]
variable [TopologicalSpace B] [IsModuleTopology F B]
variable [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

local notation "abv" => residueNormalizedAbsoluteValue F

omit [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
include F in
private theorem distribHaarChar_algebra_unit (μ : Measure B) [μ.IsAddHaarMeasure] (g : Bˣ)
    [IsTopologicalRing B] [LocallyCompactSpace B] [SecondCountableTopology B] [T2Space B] :
    distribHaarChar B g = distribHaarChar F (Units.map (Algebra.norm F : B →* F) g) := by
  obtain ⟨C⟩ : Nonempty (TopologicalSpace.PositiveCompacts B) := inferInstance
  have hC0 : μ (C : Set B) ≠ 0 := (measure_pos_of_nonempty_interior μ C.interior_nonempty).ne'
  have hCt : μ (C : Set B) ≠ ∞ := C.isCompact.measure_ne_top
  have hp : (fun x : B => ((g⁻¹ : Bˣ) : B) * x) ⁻¹' C = g • (C : Set B) := by
    ext x
    rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem]
    rfl
  have h := congrArg (fun m : Measure B => m C) (map_mul_left_addHaar_algebra (F := F) μ g⁻¹)
  rw [Measure.map_apply (measurable_const_mul _) C.isCompact.measurableSet, hp,
    Measure.smul_apply, map_inv, map_inv, inv_inv, nnreal_smul_coe_apply] at h
  exact distribHaarChar_eq_of_measure_smul_eq_mul hC0 hCt h

/-- Absolute reduced norm on units. -/
def reducedNormAbs [Algebra.IsCentral F B] [IsSimpleRing B] : Bˣ →* ℝ :=
  (abv).toMonoidHom.comp ((reducedNormOf F).comp (Units.coeHom B))

variable [Algebra.IsCentral F B] [IsSimpleRing B]

omit [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
@[simp] theorem reducedNormAbs_apply (g : Bˣ) :
    reducedNormAbs (F := F) g = abv (reducedNormOf F (g : B)) := rfl

omit [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
/-- Absolute reduced norm is strictly positive on the unit group. -/
theorem reducedNormAbs_pos (g : Bˣ) : 0 < reducedNormAbs (F := F) g :=
  (abv).pos ((g.isUnit.map (reducedNormOf F)).ne_zero)

/-- The normalized zeta integrand with respect to the multiplicative measure on units. -/
def unitZetaIntegrand (Φ f : B → ℂ) (s : ℂ) (g : Bˣ) : ℂ :=
  Φ (g : B) * f (g : B) * (reducedNormAbs (F := F) g : ℂ) ^ s

omit [TopologicalSpace B] [IsModuleTopology F B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
private theorem simpleZetaIntegrand_units (Φ f : B → ℂ) (s : ℂ) (g : Bˣ) :
    simpleZetaIntegrand abv (reducedDegree F B) Φ f s (g : B) =
      (reducedNormAbs (F := F) g ^ reducedDegree F B)⁻¹ • unitZetaIntegrand (F := F) Φ f s g := by
  let n := reducedDegree F B
  let a := reducedNormAbs (F := F) g
  have ha : 0 < a := reducedNormAbs_pos g
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (reducedDegree_pos F B).ne'
  have hpow (z : ℂ) : ((a : ℂ) ^ n) ^ z = (a : ℂ) ^ (n * z) := by
    symm
    apply Complex.cpow_nat_mul'
    · simpa only [Complex.arg_ofReal_of_nonneg ha.le, mul_zero] using neg_lt_zero.mpr Real.pi_pos
    · simpa only [Complex.arg_ofReal_of_nonneg ha.le, mul_zero] using Real.pi_pos.le
  unfold simpleZetaIntegrand reducedNormPower unitZetaIntegrand
  rw [det_mulLeft_eq_reducedNormOf_pow, map_pow]
  change Φ (g : B) * f (g : B) * ((a ^ n : ℝ) : ℂ) ^ ((s - n) / n) = _
  rw [Complex.ofReal_pow, hpow, mul_div_cancel₀ _ hn,
    Complex.cpow_sub _ _ h, Complex.cpow_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_pow, div_eq_mul_inv]
  ring

include F in
/-- The inverse regular norm density converts additive zeta integrals to Haar integrals on
units. For every test and coefficient vanishing off units, the conversion preserves both
absolute integrability and the value. -/
theorem exists_simpleZetaUnitHaar (μ : Measure B) [μ.IsAddHaarMeasure] :
    ∃ ν : Measure Bˣ, ν.IsHaarMeasure ∧
      (∀ Φ f : B → ℂ, (∀ x, ¬IsUnit x → f x = 0) → ∀ s : ℂ,
        (Integrable (simpleZetaIntegrand abv (reducedDegree F B) Φ f s) μ ↔
          Integrable (unitZetaIntegrand (F := F) Φ f s) ν) ∧
        simpleZetaIntegral abv (reducedDegree F B) μ Φ f s =
          ∫ g, unitZetaIntegrand (F := F) Φ f s g ∂ν) := by
  classical
  let _ : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
  let _ : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F B
  let _ : T2Space B := t2Space_of_finiteDimensional F B
  let _ : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F B
  let _ : CompactOpenExhaustion B := compactOpenExhaustion_of_finiteDimensional F B
  let _ : NonarchimedeanAddGroup B :=
    { toIsTopologicalAddGroup := inferInstance
      is_nonarchimedean := fun U hU => by
        obtain ⟨L, _, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset U hU
        exact ⟨⟨L, hLo⟩, hLU⟩ }
  let _ : TotallyDisconnectedSpace B := inferInstance
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)
  let _ : TotallyDisconnectedSpace Bˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨w, _, hw, hν⟩ := unitHaarDensity hval μ
  let η := μ.comap (Units.val : Bˣ → B)
  refine ⟨η.withDensity (fun g => (w g : ℝ≥0∞)), hν, ?_⟩
  have hweight (g : Bˣ) : (w g : ℝ) =
      (reducedNormAbs (F := F) g ^ reducedDegree F B)⁻¹ := by
    have h := congrArg ENNReal.toReal (hw g)
    rw [ENNReal.toReal_inv, ENNReal.coe_toReal, ENNReal.coe_toReal,
      distribHaarChar_algebra_unit (F := F) μ, Langlands.HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F] at h
    change (w g : ℝ) = (abv (LinearMap.det (LinearMap.mulLeft F (g : B))))⁻¹ at h
    rwa [det_mulLeft_eq_reducedNormOf_pow, map_pow] at h
  intro Φ f hf s
  let H := simpleZetaIntegrand abv (reducedDegree F B) Φ f s
  let Z := unitZetaIntegrand (F := F) Φ f s
  let U := Set.range (Units.val : Bˣ → B)
  have hj := hval.measurableEmbedding
  have hi : U.indicator H = H := by
    funext x
    by_cases hx : x ∈ U
    · exact Set.indicator_of_mem hx _
    rw [Set.indicator_of_notMem hx]
    symm
    change Φ x * f x * _ = 0
    rw [hf x (fun ⟨g, hg⟩ => hx ⟨g, hg⟩), mul_zero, zero_mul]
  have heq : H ∘ (Units.val : Bˣ → B) = fun g => w g • Z g := by
    funext g
    change H (g : B) = (w g : ℝ) • Z g
    rw [hweight]
    exact simpleZetaIntegrand_units Φ f s g
  constructor
  · change Integrable H μ ↔ Integrable Z _
    rw [integrable_withDensity_iff_integrable_smul w.continuous.measurable, ← heq,
      ← hj.integrable_map_iff, show η.map Units.val = μ.restrict U from hj.map_comap μ]
    change Integrable H μ ↔ IntegrableOn H U μ
    rw [← integrable_indicator_iff (s := U) hj.measurableSet_range, hi]
  · change (∫ x, H x ∂μ) = ∫ g, Z g ∂_
    rw [integral_withDensity_eq_integral_smul w.continuous.measurable, ← heq]
    change (∫ x, H x ∂μ) = ∫ g : Bˣ, H (g : B) ∂η
    rw [← hj.integral_map, show η.map Units.val = μ.restrict U from hj.map_comap μ,
      ← integral_indicator hj.measurableSet_range, hi]

end Langlands.GodementJacquet.SimpleAlgebra
