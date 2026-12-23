import Langlands.Covering.KazhdanPatterson.KPTraceArchPowerMeasure
import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedFinite

/-! # Prescribed central measures and test multipliers at complex places -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open KTheory NumberField BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.Analysis KPArchRadial KPArchRadial.ComplexPlace
open GeneralLinear (scalar scalarCenterContinuousEquiv)
open NormalizedTwoCocycle.Extension (inl projection sectionMap projection_surjective)
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported NNReal
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : InfinitePlace K)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "hv" => IsTotallyComplex.isComplex v
local notation "F" => placeCompletion K w
local notation "L" => GeneralLinear (r+1) F
local notation "G" => GeneralLinear (r+1) ℂ
local notation "B" => baseChange K F (r+1)
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "Z" => Subgroup.center E
local notation "e" => linearModel hv (r+1)
local notation "A" => rootsOfUnity n K
namespace KPTraceCoverData
local notation "δ" => kpCenterDegree (r+1) n c
local notation "Q" => n / (δ)
local notation "b₀" => ((δ : ℝ≥0)⁻¹ : ℝ≥0)

private theorem project_archCentreMap [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace (Subgroup.center L)] [BorelSpace (Subgroup.center L)] [MeasurableSpace Z]
    (m : Measure Fˣ) [IsHaarMeasure m] (q : Measure A) [IsProbabilityMeasure q] :
    letI := C.topology
    ∀ [BorelSpace Z], kpTraceProjectedCentre S (Q)
      (m.map (scalarCenterContinuousEquiv (Nat.succ_pos r)))
      ((δ : ℝ≥0) • (q.prod m).map (C.archCentreMap v)) := by
  let := C.topology
  have := C.group
  intro _
  obtain ⟨_,_⟩ := completion_units_topology v
  let j := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let π := kpTraceCentreProjection S
  have hπ : Continuous π := ((C.proj w).continuous.comp continuous_subtype_val).subtype_mk _
  have hj : Measurable j := j.continuous.measurable
  let f := fun z : Subgroup.center L => z ^ (Q)
  have hf : Measurable f := (continuous_pow (Q)).measurable
  have hp : Measurable (fun x : Fˣ => x ^ (δ)) := (continuous_pow (δ)).measurable
  have hcomm : π ∘ C.archCentreMap v = (f ∘ j) ∘ (fun x : Fˣ => x ^ (δ)) ∘ Prod.snd := by
    funext a
    change π (C.archCentreMap v a) = (j (a.2 ^ (δ))) ^ (Q)
    rw [← map_pow,← pow_mul,Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)]
    apply Subtype.ext
    change projection S (inl S a.1 * C.archTestLift v (scalar (a.2 ^ n))) = scalar (a.2 ^ n)
    rw [map_mul,show projection S (inl S a.1) = 1 from rfl, one_mul]
    rfl
  have hd : 0 < (δ) := Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd _ _ _) (NeZero.pos n)
  unfold kpTraceProjectedCentre
  rw [Measure.map_smul _ hπ.measurable.aemeasurable,
    Measure.map_map hπ.measurable (C.archCentreMap_proper v).continuous.measurable, hcomm,
    ← Measure.map_map (hf.comp hj) (hp.comp measurable_snd),← Measure.map_map hp measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,completion_map_pow v m _ hd,
    Measure.map_smul _ (hf.comp hj).aemeasurable,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hd.ne'),
    Measure.map_map hf hj]

open _root_.Topology Filter in
private theorem archCentre_normalized [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [MeasurableSpace (Subgroup.center L)] [BorelSpace (Subgroup.center L)] [MeasurableSpace Z]
    (m : Measure Fˣ) [IsHaarMeasure m] : letI := C.topology
    ∀ [BorelSpace Z], ∃ p : Measure Z, IsHaarMeasure p ∧
      kpTraceProjectedCentre S (Q) (m.map (scalarCenterContinuousEquiv (Nat.succ_pos r))) p ∧
      ∀ (η : Z →* ℂˣ), Continuous η → (∀ a, η ⟨inl S a, (S).inl_mem_center a⟩ = C.ε.val a) →
      ∀ (f : G → ℂ), Continuous f →
      centerAverage p η ((b₀ : ℂ) • coverTest hv C f) =
        coverTest hv C (fun g => ∫ a, f (e (scalar (a ^ n)) * g) * (η (C.archCentrePower v a) : ℂ) ∂m) := by
  let := C.topology
  have := C.group
  intro _
  obtain ⟨_,_,_⟩ := cover_topology hv C
  obtain ⟨_,_⟩ := completion_units_topology v
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  let : MeasurableSpace A := borel _
  have : BorelSpace A := ⟨rfl⟩
  let q := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)
  have hq : IsProbabilityMeasure q := ⟨haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts A))⟩
  let h := C.archCentreMap v
  have ht : IsProperMap h := C.archCentreMap_proper v
  have hh := isHaarMeasure_map (q.prod m) h ht.continuous (C.archCentreMap_surjective v)
    (hasBasis_cocompact.tendsto_right_iff.mpr fun _ hk =>
      (ht.isCompact_preimage hk).compl_mem_cocompact)
  have hd : 0 < (δ) := Nat.pos_of_dvd_of_pos (kpCenterDegree_dvd _ _ _) (NeZero.pos n)
  have hd' : (δ : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨(δ : ℝ≥0) • (q.prod m).map h, IsHaarMeasure.nnreal_smul _ hd',
    C.project_archCentreMap v m q,fun η hη hε f hf => ?_⟩
  rw [kpTrace_centerAverage_rescale,inv_smul_smul₀ hd']
  funext y
  let u := coverTest hv C f
  have hm : Continuous (fun z : Z => u (z.val * y) * (η z : ℂ)) :=
    ((continuous_coverTest hv C hf).comp (continuous_subtype_val.mul continuous_const)).mul
      (Units.continuous_val.comp hη)
  let k (a : Fˣ) := u (C.archTestLift v (scalar (a^n)) * y) * (η (C.archCentrePower v a) : ℂ)
  have hk (a : Fˣ) : k a = (phase hv C y : ℂ) * (f (e (scalar (a^n)) * project hv C y) *
      (η (C.archCentrePower v a) : ℂ)) := by
    have hs : phase hv C (C.archTestLift v (scalar (a^n))) = 1 := by
      change C.ε.val⁻¹ ((splitEquiv hv C ((splitEquiv hv C).symm (1,scalar (a^n)))).1) = 1
      rw [MulEquiv.apply_symm_apply]
      exact map_one _
    unfold k u coverTest
    rw [map_mul, map_mul, hs, one_mul, mul_assoc]
    rfl
  unfold centerAverage
  rw [integral_map ht.continuous.measurable.aemeasurable hm.aestronglyMeasurable]
  trans ∫ a : A × Fˣ, k a.2 ∂q.prod m
  · apply integral_congr_ae
    filter_upwards with a
    let z : Z := ⟨inl S a.1, (S).inl_mem_center a.1⟩
    change coverTest hv C f (inl S a.1 * C.archTestLift v (scalar (a.2^n)) * y) *
      (η (z * C.archCentrePower v a.2) : ℂ) = k a.2
    rw [mul_assoc, coverTest_anti, map_mul, show η z = C.ε.val a.1 from hε _, Units.val_mul,
      mul_mul_mul_comm, ← Units.val_mul]
    change ((C.ε.val a.1)⁻¹ * C.ε.val a.1 : ℂˣ).val * k a.2 = _
    rw [inv_mul_cancel, Units.val_one, one_mul]
  rw [integral_fun_snd, probReal_univ, one_smul, coverTest, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hk)

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- The projection property and the matching test multiplier for a complex place. -/
def ArchMeasures [MeasurableSpace (Subgroup.center L)] [MeasurableSpace Z]
    (m : Measure (Subgroup.center L)) (p : Measure Z) : Prop :=
  letI := C.topology
  kpTraceProjectedCentre S (Q) m p ∧
      ∀ (ξ : Subgroup.center L →* ℂˣ) (η : Z →* ℂˣ), Continuous ξ → Continuous η →
      (∀ a, η ⟨inl S a, (S).inl_mem_center a⟩ = C.ε.val a) →
      (∀ a, η (C.archCentrePower v a) = ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) a)) →
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : ℝ) (j : ℕ)
      (x : GeneralLinear (r+1) K), IsRegularSemisimple (x ^ n) →
        kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
          (centerAverage m ξ (linearPower hv μ n R j))
          (centerAverage p η ((b₀ : ℂ) • coverPower hv C μ R j))

/-- Each linear central Haar measure admits a covering Haar measure with the
prescribed projection and matching multiplier. -/
def NormalizedArchStatement : Prop :=
  ∀ [MeasurableSpace (Subgroup.center L)] [BorelSpace (Subgroup.center L)] [MeasurableSpace Z]
    (m : Measure (Subgroup.center L)) [IsHaarMeasure m], letI := C.topology
    ∀ [BorelSpace Z], ∃ p : Measure Z, IsHaarMeasure p ∧ C.ArchMeasures v m p

theorem normalizedArch : C.NormalizedArchStatement v := by
  let := C.topology
  intro _ _ _ m _ _
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let d := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let l := m.map d.symm
  have hl : IsHaarMeasure l := d.symm.isHaarMeasure_map m
  obtain ⟨p,hp,heq,h⟩ := C.archCentre_normalized v l
  have hm : l.map d = m := by
    rw [show l = m.map d.symm from rfl, Measure.map_map (show Measurable d from d.continuous.measurable)
      (show Measurable d.symm from d.symm.continuous.measurable),
      show d ∘ d.symm = id from funext d.apply_symm_apply, Measure.map_id]
  rw [hm] at heq
  refine ⟨p,hp,heq,?_⟩
  intro ξ η hξ hη hε ha _ _ μ _ R j x hx ν hν hi
  let χ := ξ.comp d.toMonoidHom
  have hc : Continuous χ := hξ.comp d.continuous
  have hd : χ.comp d.symm.toMonoidHom = ξ := MonoidHom.ext fun z => congrArg ξ (d.apply_symm_apply z)
  have he := centerAverage_scalar (Nat.succ_pos r) l χ (linearPower hv μ n R j)
  rw [show scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r) = d from rfl, hm, hd] at he
  let u := compactlySupportedMulConvolutionPowers μ (radialTarget (r+1) R) j
  rw [he, coverPower, h η hη hε (fun g => ((n : ℂ) ^ (r+1))⁻¹ ^ j * u g)
    (continuous_const.mul u.continuous), coverIntegral_eq]
  refine (powers_average v μ n R j x hx l χ hc ν hν hi).trans ?_
  congr 2
  funext y
  unfold glCentralAverage targetPowerPullback
  apply integral_congr_ae
  filter_upwards with a
  have hs : Commute (scalar a) y := Matrix.GeneralLinearGroup.scalar_commute _ _
  rw [← map_pow,hs.mul_pow, ← map_pow, map_mul, map_pow (linearModel hv (r+1)) y, ha]
  rfl

end KPTraceCoverData
end Langlands.KazhdanPatterson
