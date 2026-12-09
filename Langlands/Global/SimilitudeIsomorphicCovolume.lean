import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.SimilitudeFiniteTraceTransport
import Langlands.Global.SimilitudeRationalSlice
import Langlands.Global.SimilitudeRealSliceHaar
import Langlands.Global.SimilitudeSliceDensityTransport
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerQuotient
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Similitude covolumes under rational algebra equivalences -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped TensorProduct ENNReal

set_option autoImplicit false

namespace Langlands.Global

open Shimura.AlgebraInvolution QuotientIntegration

attribute [local instance] finiteAdelicBorel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance {B : Type} [Ring B] [Algebra ℚ B] (σ : Shimura.AlgebraInvolution ℚ B) :
    BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  (σ τ : Shimura.AlgebraInvolution ℚ B) (e : B ≃ₐ[ℚ] B)
  (he : ∀ x, e (σ x) = τ (e x))

local notation "Af" => FiniteAdeles ℚ
local notation "eR" R:max => Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[R] R) e

/-- The adelic slice equivalence descends to the left quotients by the rational subgroups. -/
def similitudeSliceQuotientHomeomorph :
    LeftQuotient σ.rationalSliceSubgroup ≃ₜ LeftQuotient τ.rationalSliceSubgroup :=
  LeftCosetSpace.congrHomeomorph σ.rationalSliceSubgroup τ.rationalSliceSubgroup
    (similitudeAdelicSliceEquiv σ τ e he) (similitudeAdelicSliceEquiv_map_rational σ τ e he)

/-- A rational algebra equivalence intertwining the involutions carries trace-compatible
slice Haar measures to each other. -/
theorem AreTraceCompatible.map_adelicSlice [IsSimpleRing B]
    {m : Measure σ.SlicePoints} {m' : Measure τ.SlicePoints}
    (hm : AreTraceCompatible σ τ m m') :
    Measure.map (similitudeAdelicSliceEquiv σ τ e he) m = m' := by
  obtain ⟨μ₁, μf, μ₁', μf', c, hσ, hτ, hdσ, hdτ, Λ, hΛ, hlevel⟩ := hm
  let r := similitudeRealSliceEquiv σ τ (eR ℝ) (baseChange_congr_involution σ τ e he ℝ)
  let f := similitudePointsContinuousEquiv σ τ Af (eR Af)
    (baseChange_congr_involution σ τ e he Af)
  let E := similitudeAdelicSliceEquiv σ τ e he
  let : μ₁.IsHaarMeasure := hσ.slice_haar
  let : μ₁'.IsHaarMeasure := hτ.slice_haar
  let : μf.IsHaarMeasure := hσ.finite_haar
  let : μf'.IsHaarMeasure := hτ.finite_haar
  let : m.IsHaarMeasure := hσ.haar
  let : m'.IsHaarMeasure := hτ.haar
  let : (μ₁.map r).IsHaarMeasure := r.isHaarMeasure_map μ₁
  have hr : μ₁' = μ₁.map r :=
    (hdσ.map_of_algEquiv σ τ (eR ℝ) (baseChange_congr_involution σ τ e he ℝ)).haar_eq hdτ
  have hfinite : AreFiniteCongruenceTraceCompatible σ τ μf μf' Λ := hlevel
  have hrev : ∀ x, e.symm (τ x) = σ (e.symm x) := equiv_symm_involution σ τ e he
  have hf : μf' = μf.map f := hfinite.eq_map hΛ.fg hΛ.span
    (Algebra.TensorProduct.congr (AlgEquiv.refl : Af ≃ₐ[Af] Af) e.symm)
    (baseChange_congr_involution τ σ e.symm hrev Af)
  let : T2Space (τ.Points ℝ) := τ.points_t2Space ℝ
  let : T2Space τ.SlicePoints := τ.slicePoints_t2Space
  let : LocallyCompactSpace (τ.Points ℝ) := τ.points_locallyCompactSpace ℝ
  let : LocallyCompactSpace τ.realSlice := τ.isClosed_realSlice.locallyCompactSpace
  let : LocallyCompactSpace τ.SlicePoints := τ.slicePoints_locallyCompactSpace
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (τ.Points ℝ) :=
    Shimura.KottwitzLocal.points_secondCountableTopology τ ℝ
  let : SecondCountableTopology τ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (τ.realSlice : Set (τ.Points ℝ))
  let : SecondCountableTopology τ.FiniteAdelicPoints :=
    Shimura.KottwitzLocal.points_secondCountableTopology τ Af
  let : SecondCountableTopology τ.SlicePoints :=
    inferInstanceAs (SecondCountableTopology (τ.realSlice × τ.FiniteAdelicPoints))
  obtain ⟨S, hSc, hS⟩ := exists_compact_mem_nhds (1 : τ.realSlice)
  obtain ⟨T, hTc, hT⟩ := exists_compact_mem_nhds (1 : τ.FiniteAdelicPoints)
  let U : Set τ.SlicePoints := S ×ˢ T
  have hUc : IsCompact U := hSc.prod hTc
  have hpre : E ⁻¹' U = (r ⁻¹' S) ×ˢ (f ⁻¹' T) := rfl
  have hE : Measurable (E : σ.SlicePoints → τ.SlicePoints) := E.continuous.measurable
  have hrm : Measurable (r : σ.realSlice → τ.realSlice) := r.continuous.measurable
  have hfm : Measurable (f : σ.FiniteAdelicPoints → τ.FiniteAdelicPoints) :=
    f.continuous.measurable
  have hrect : (m.map E) U = m' U := by
    rw [Measure.map_apply hE hUc.measurableSet, hpre,
      hσ.rectangle _ _ (hrm hSc.measurableSet) (hfm hTc.measurableSet)]
    change μ₁ (r ⁻¹' S) * μf (f ⁻¹' T) = m' (S ×ˢ T)
    rw [hτ.rectangle _ _ hSc.measurableSet hTc.measurableSet, hr, hf,
      Measure.map_apply hrm hSc.measurableSet, Measure.map_apply hfm hTc.measurableSet]
  have hpos : m' U ≠ 0 := by
    change m' (S ×ˢ T) ≠ 0
    rw [hτ.rectangle _ _ hSc.measurableSet hTc.measurableSet]
    exact mul_ne_zero (μ₁'.measure_pos_of_mem_nhds hS).ne' (μf'.measure_pos_of_mem_nhds hT).ne'
  let : (m.map E).IsHaarMeasure := E.isHaarMeasure_map m
  let a := haarScalarFactor (m.map E) m'
  have ha : m.map E = a • m' := isMulLeftInvariant_eq_smul _ _
  have haU : (a : ℝ≥0∞) * m' U = 1 * m' U := by
    simpa only [Measure.smul_apply, nnreal_smul_coe_apply, one_mul] using
      (congrArg (fun μ : Measure τ.SlicePoints => μ U) ha).symm.trans hrect
  have ha1 : a = 1 := ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hUc.measure_lt_top.ne).mp haU)
  simpa only [ha1, one_smul] using ha

set_option maxHeartbeats 600000 in
/-- For trace-compatible Haar measures, the induced quotient isomorphism preserves the measures
compatible with rational counting measures. -/
theorem AreTraceCompatible.map_sliceQuotient [IsSimpleRing B]
    {m : Measure σ.SlicePoints} {m' : Measure τ.SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient τ.rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ τ m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible τ.rationalSliceSubgroup m' Measure.count ν') :
    Measure.map (similitudeSliceQuotientHomeomorph σ τ e he) ν = ν' := by
  have hmap := isCompatible_map_count (similitudeAdelicSliceEquiv σ τ e he)
    (similitudeAdelicSliceEquiv_map_rational σ τ e he) m ν hν
  rw [hm.map_adelicSlice σ τ e he] at hmap
  let : LocallyCompactSpace τ.SlicePoints := τ.slicePoints_locallyCompactSpace
  let : DiscreteTopology τ.rationalSliceSubgroup :=
    SetLike.isDiscrete_iff_discreteTopology.mp τ.isDiscrete_rationalSliceSubgroup
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure τ.rationalSliceSubgroup) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure τ.rationalSliceSubgroup).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  exact hmap.unique τ.isClosed_rationalSliceSubgroup hν'

include e he in
/-- Trace-compatible measures give equal covolumes when the involutions are intertwined by a
rational algebra equivalence. -/
theorem similitudeCovolume_eq_of_rational_algEquiv [IsSimpleRing B]
    {m : Measure σ.SlicePoints} {m' : Measure τ.SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient τ.rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ τ m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible τ.rationalSliceSubgroup m' Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  rw [← hm.map_sliceQuotient σ τ e he hν hν',
    Measure.map_apply (similitudeSliceQuotientHomeomorph σ τ e he).continuous.measurable
      MeasurableSet.univ, Set.preimage_univ]

end Langlands.Global
