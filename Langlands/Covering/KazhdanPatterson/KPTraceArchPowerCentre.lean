import Langlands.Covering.KazhdanPatterson.KPTraceArchScalarAverage
import Langlands.Covering.KazhdanPatterson.KPTraceArchProduct
import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch

/-! # Central measures in split complex coordinates -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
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

namespace KPArchRadial.ComplexPlace

theorem completion_pow_surjective (k : ℕ) (hk : 0 < k) :
    Function.Surjective (fun a : Fˣ => a ^ k) := by
  let φ : Fˣ ≃* ℂˣ := Units.mapEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv
  intro a
  obtain ⟨b,hb⟩ := surjective_units_pow hk (φ a)
  exact ⟨φ.symm b, φ.injective (by rw [map_pow,φ.apply_symm_apply]; exact hb)⟩

omit [IsTotallyComplex K] in
theorem completion_units_topology : LocallyCompactSpace Fˣ ∧ SecondCountableTopology Fˣ := by
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K 1 w
  let j := (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos 0)).toHomeomorph
  have hc : IsClosed (Subgroup.center (GeneralLinear 1 F) : Set (GeneralLinear 1 F)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  exact ⟨j.locallyCompactSpace_iff.mpr hc.locallyCompactSpace,
    (Topology.IsEmbedding.subtypeVal.comp j.isEmbedding).secondCountableTopology⟩

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

theorem powers_average [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    (n : ℕ) [NeZero n] (R : ℝ) (j : ℕ) (x : GeneralLinear (r+1) K) (hx : IsRegularSemisimple (x ^ n))
    [MeasurableSpace Fˣ] [BorelSpace Fˣ] (m : Measure Fˣ) [IsHaarMeasure m]
    (χ : Fˣ →* ℂˣ) (hχ : Continuous χ) (ν : Measure (LeftQuotient (glCentralizer (B x))))
    (hν : ν.Regular) (hi : ∀ y, MeasurePreserving (rightTranslate _ y) ν ν) :
    (kpTracePlaceWeyl x w : ℂ) * orbitalIntegral (B x) ν (glCentralAverage m χ (linearPower hv μ n R j)) =
      (kpTracePlaceWeyl (x ^ n) w : ℂ) * orbitalIntegral (B x) ν
        (glCentralAverage m χ (targetPowerPullback hv μ n R j)) := by
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K (r+1) w
  obtain ⟨_,_⟩ := completion_units_topology v
  have hx' : IsRegularSemisimple (B x ^ n) := by
    rw [← map_pow]
    exact isRegularSemisimple_baseChange hx
  obtain ⟨hf,hfc,_⟩ := linearPower_input hv μ n R j
  let t := compactlySupportedMulConvolutionPowers μ (radialTarget (r+1) R) j
  refine scalarAverageTransfer (Nat.succ_pos r) (NeZero.pos n) (completion_pow_surjective v)
    hx' (powers_scalar_transfer hv μ n R j x hx) hf hfc
    (continuous_const.mul (t.continuous.comp ((e).continuous.pow n))) ?_ m χ hχ ν hν hi
  refine ⟨_, (t.hasCompactSupport.comp_homeomorph (e).toHomeomorph).isCompact, fun y hy => ?_⟩
  apply subset_tsupport
  change t (e (y ^ n)) ≠ 0
  rw [map_pow]
  exact (mul_ne_zero_iff.mp hy).2

end KPArchRadial.ComplexPlace
namespace KPTraceCoverData

theorem archTestLift_central (a : Fˣ) : C.archTestLift v (scalar a) ∈ Z := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply (splitEquiv hv C).injective
  rw [map_mul, map_mul]
  have hs : splitEquiv hv C (C.archTestLift v (scalar a)) = (1, scalar a) :=
    (splitEquiv hv C).apply_symm_apply _
  rw [hs]
  exact Prod.ext (by simp) (Matrix.GeneralLinearGroup.scalar_commute a _).symm

/-- The split lift of a scalar power. -/
def archCentrePower : Fˣ →* Z :=
  ((C.archTestLift v).comp ((GeneralLinear.scalar (n := r+1)).comp (powMonoidHom n))).codRestrict
    _ (fun a => C.archTestLift_central v (a^n))

/-- The coefficient and a scalar power together cover the whole centre. -/
def archCentreMap : A × Fˣ →* Z where
  toFun x := (⟨inl S x.1, (S).inl_mem_center x.1⟩ : Z) * C.archCentrePower v x.2
  map_one' := by simp
  map_mul' x y := by
    apply Subtype.ext
    change inl S (x.1 * y.1) * (C.archCentrePower v (x.2 * y.2)).val =
      inl S x.1 * (C.archCentrePower v x.2).val * (inl S y.1 * (C.archCentrePower v y.2).val)
    rw [map_mul, map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (inl S y.1),
      Subgroup.mem_center_iff.mp (C.archCentrePower v x.2).property, mul_assoc]

theorem archCentreMap_surjective : Function.Surjective (C.archCentreMap v) := by
  intro z
  have hz : projection S z.val ∈ Subgroup.center L := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨y,rfl⟩ := projection_surjective S g
    rw [← map_mul, ← map_mul,Subgroup.mem_center_iff.mp z.property y]
  obtain ⟨a,ha⟩ := (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).surjective ⟨_,hz⟩
  obtain ⟨t,rfl⟩ := completion_pow_surjective v n (NeZero.pos n) a
  have he : projection S z.val = scalar (t ^ n) := congrArg Subtype.val ha.symm
  have h : z.val * (C.archCentrePower v t).val⁻¹ ∈ (inl S).range := by
    rw [NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection, MonoidHom.mem_ker,
      map_mul, map_inv, he]
    exact mul_inv_cancel _
  obtain ⟨b,hb⟩ := h
  exact ⟨(b,t),Subtype.ext (mul_inv_eq_iff_eq_mul.mp hb.symm).symm⟩

theorem archCentreMap_finite : Set.Finite ((C.archCentreMap v).ker : Set (A × Fˣ)) := by
  have hf : Set.Finite (rootsOfUnity n F : Set Fˣ) := Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity n F))
  refine ((Set.finite_univ (α := A)).prod hf).subset ?_
  rintro ⟨a,t⟩ ht
  have h := congrArg (fun z : Z => projection S z.val) (MonoidHom.mem_ker.mp ht)
  change projection S (inl S a * C.archTestLift v (scalar (t ^ n))) = projection S 1 at h
  rw [map_mul, map_one, show projection S (inl S a) = 1 from rfl, one_mul] at h
  refine ⟨Set.mem_univ _, (mem_rootsOfUnity _ _).mpr ?_⟩
  apply (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).injective
  rw [map_one]
  exact Subtype.ext h


open _root_.Topology Filter in
theorem archCentreMap_proper [TopologicalSpace A] [DiscreteTopology A] : letI := C.topology
    IsProperMap (C.archCentreMap v) := by
  let := C.topology
  have := C.group
  obtain ⟨_,_,_⟩ := cover_topology hv C
  obtain ⟨_,_⟩ := completion_units_topology v
  have hz : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace Z := hz.locallyCompactSpace
  have hc : Continuous (C.archCentreMap v) := by
    have hi : Continuous (inl S) := continuous_of_discreteTopology
    have hs : Continuous (scalar (n := r+1) (R := F)) := GeneralLinear.scalarContinuous.continuous
    exact ((hi.comp continuous_fst).mul ((C.continuous_archTestLift v).comp
      (hs.comp (continuous_snd.pow n)))).subtype_mk _
  have h := C.archCentreMap_surjective v
  exact Global.isProperMap_groupHom_of_finiteKernel hc
    ((C.archCentreMap v).isOpenMap_of_sigmaCompact h hc) h (C.archCentreMap_finite v)

open private exists_central_rescaling from Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch
open _root_.Topology Filter in
theorem archCentre_rescaling [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace Z]
    (m : Measure Fˣ) [IsHaarMeasure m] (p : Measure Z) : letI := C.topology
    ∀ [BorelSpace Z] [IsHaarMeasure p], ∃ b : ℝ≥0, 0 < b ∧
      ∀ (η : Z →* ℂˣ), Continuous η → (∀ a, η ⟨inl S a, (S).inl_mem_center a⟩ = C.ε.val a) →
      ∀ (f : G → ℂ), Continuous f →
      centerAverage p η ((b : ℂ) • coverTest hv C f) =
        coverTest hv C (fun g => ∫ a, f (e (scalar (a ^ n)) * g) * (η (C.archCentrePower v a) : ℂ) ∂m) := by
  let := C.topology
  have := C.group
  intro _ _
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
  obtain ⟨b,hb,hb'⟩ := exists_central_rescaling p ((q.prod m).map h)
  refine ⟨b,hb,fun η hη hε f hf => ?_⟩
  rw [hb']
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

/-- For given central measures a single positive rescaling of the covering
factor gives matching after averaging, uniformly in the radial tests. -/
def ArchPowerCentreStatement : Prop :=
  ∀ [MeasurableSpace (Subgroup.center L)] [BorelSpace (Subgroup.center L)] [MeasurableSpace Z]
    (m : Measure (Subgroup.center L)) [IsHaarMeasure m] (p : Measure Z), letI := C.topology
    ∀ [BorelSpace Z] [IsHaarMeasure p], ∃ b : ℝ≥0, 0 < b ∧
      ∀ (ξ : Subgroup.center L →* ℂˣ) (η : Z →* ℂˣ), Continuous ξ → Continuous η →
      (∀ a, η ⟨inl S a, (S).inl_mem_center a⟩ = C.ε.val a) →
      (∀ a, η (C.archCentrePower v a) = ξ (scalarCenterContinuousEquiv (Nat.succ_pos r) a)) →
      ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : ℝ) (j : ℕ)
      (x : GeneralLinear (r+1) K), IsRegularSemisimple (x ^ n) →
        kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
          (centerAverage m ξ (linearPower hv μ n R j))
          (centerAverage p η ((b : ℂ) • coverPower hv C μ R j))

theorem archPowerCentre : C.ArchPowerCentreStatement v := by
  let := C.topology
  intro _ _ _ m _ p _ _
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let d := scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)
  let l := m.map d.symm
  have hl : IsHaarMeasure l := d.symm.isHaarMeasure_map m
  obtain ⟨b,hb,h⟩ := C.archCentre_rescaling v l p
  refine ⟨b,hb,?_⟩
  intro ξ η hξ hη hε ha _ _ μ _ R j x hx ν hν hi
  let χ := ξ.comp d.toMonoidHom
  have hc : Continuous χ := hξ.comp d.continuous
  have hm : l.map d = m := by
    rw [show l = m.map d.symm from rfl, Measure.map_map (show Measurable d from d.continuous.measurable)
      (show Measurable d.symm from d.symm.continuous.measurable),
      show d ∘ d.symm = id from funext d.apply_symm_apply, Measure.map_id]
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
