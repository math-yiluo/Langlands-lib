import Langlands.Covering.KazhdanPatterson.KPTraceNormalizedScalings
import Langlands.Covering.KazhdanPatterson.KPWildAuxiliary
import Langlands.Covering.KazhdanPatterson.KPLocalLiftedIwahori

/-! # Simultaneous central measure choices in the restricted product -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open scoped ENNReal NNReal

private theorem normalize_central_level {G A : Type} [Group G] [CommGroup A]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (σ : CentralTwoCocycle G A)
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [MeasurableSpace (Subgroup.center G)]
    [BorelSpace (Subgroup.center G)] [MeasurableSpace (Subgroup.center σ.Extension)]
    [BorelSpace (Subgroup.center σ.Extension)] (hπ : Continuous (projection σ)) (q : ℕ)
    (U : Subgroup G) (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G))
    (hu : ∀ z : Subgroup.center G, z.val ^ q ∈ U ↔ z.val ∈ U)
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center σ.Extension))
    [m.IsHaarMeasure] [p.IsHaarMeasure] (h : kpTraceProjectedCentre σ q m p) :
    ∃ (m' : Measure (Subgroup.center G)) (p' : Measure (Subgroup.center σ.Extension)),
      m'.IsHaarMeasure ∧ p'.IsHaarMeasure ∧ kpTraceProjectedCentre σ q m' p' ∧
      m' {z | z.val ∈ U} = 1 ∧ p' {z | projection σ z.val ∈ U} = 1 := by
  let T : Set (Subgroup.center G) := {z | z.val ∈ U}
  have ht : IsOpen T := ho.preimage continuous_subtype_val
  have hz : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center,← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hk : IsCompact T := hz.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hn : m T ≠ 0 := (ht.measure_pos m ⟨1,U.one_mem⟩).ne'
  have hf : m T ≠ ⊤ := hk.measure_lt_top.ne
  have hπ' : Measurable (kpTraceCentreProjection σ) :=
    (show Continuous (kpTraceCentreProjection σ) from
      (hπ.comp continuous_subtype_val).subtype_mk _).measurable
  have hq : Measurable (fun z : Subgroup.center G => z ^ q) := (continuous_pow q).measurable
  have he : (fun z : Subgroup.center G => z ^ q) ⁻¹' T = T := Set.ext hu
  have hp : p {z | projection σ z.val ∈ U} = m T := by
    change p (kpTraceCentreProjection σ ⁻¹' T) = m T
    rw [← Measure.map_apply hπ' ht.measurableSet,h,Measure.map_apply hq ht.measurableSet,he]
  let b := (m T)⁻¹
  have hb : b ≠ 0 := ENNReal.inv_ne_zero.mpr hf
  have hb' : b ≠ ⊤ := ENNReal.inv_ne_top.mpr hn
  refine ⟨b • m,b • p,IsHaarMeasure.smul _ hb hb',IsHaarMeasure.smul _ hb hb',?_,?_,?_⟩
  · unfold kpTraceProjectedCentre
    rw [Measure.map_smul _ hπ'.aemeasurable, Measure.map_smul _ hq.aemeasurable,h]
  · exact ENNReal.inv_mul_cancel hn hf
  · rw [Measure.smul_apply,hp]
    exact ENNReal.inv_mul_cancel hn hf

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open GeneralLinear.Iwasawa
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "σ" => (D).localCocycle
local notation "q₀" => n / kpCenterDegree (r+1) n c

set_option backward.isDefEq.respectTransparency false in
omit [NeZero n] in
theorem central_pow_integral (v : Global.FinitePlace K) (q : ℕ) (hq : q ≠ 0)
    (z : Subgroup.center ((L) (.inl v))) : z.val ^ q ∈ I (.inl v) ↔ z.val ∈ I (.inl v) := by
  let F := (HeightOneSpectrum.adicAbv K v).Completion
  refine ⟨fun h => ?_, fun h => Subgroup.pow_mem _ h _⟩
  obtain ⟨a,rfl⟩ := (scalarCenterContinuousEquiv (R := F) (Nat.succ_pos r)).surjective z
  change (scalar a : GeneralLinear (r+1) F) ^ q ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O (.inl v)) at h
  change (scalar a : GeneralLinear (r+1) F) ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O (.inl v))
  rw [← map_pow,kpNumberFieldIntegralRings_finite_eq v] at h
  rw [kpNumberFieldIntegralRings_finite_eq v]
  change scalar (a ^ q) ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F) at h
  change scalar a ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
  rw [← diagonalUnits_const_eq_scalar,diagonalUnits_mem_integralSubgroup_iff] at h ⊢
  exact fun i => mem_unitGroup_of_pow_mem hq (h i)

variable (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)
variable [IsTotallyComplex K]

private def localPrescription [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))] : ∀ w : V, Measure (Subgroup.center ((L) w)) →
    Measure (Subgroup.center (B w)) → Prop
  | .inl v, m, p => if hv : v ∈ S₀ then
      @FiniteMeasures K _ _ n r _ hζ c C v (d ⟨v,hv⟩) (ms (.inl v)) (ps (.inl v)) m p
    else m {z | z.val ∈ I (.inl v)} = 1 ∧ p {z | projection (σ (.inl v)) z.val ∈ I (.inl v)} = 1
  | .inr v, m, p => C.ArchMeasures v m p

private theorem exists_localPrescription (hr : 0 < r)
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))], ∀ w : V,
      ∃ (m : Measure (Subgroup.center ((L) w))) (p : Measure (Subgroup.center (B w))),
        m.IsHaarMeasure ∧ p.IsHaarMeasure ∧ kpTraceProjectedCentre (σ w) (q₀) m p ∧
        C.localPrescription S₀ d w m p := by
  let := C.topology
  let := C.group
  intro _ w
  obtain ⟨_,_,_⟩ := kpTrace_place_topology K (r+1) w
  cases w with
  | inr v =>
    have hc : IsClosed (Subgroup.center ((L) (.inr v)) : Set ((L) (.inr v))) := by
      rw [Subgroup.coe_center,← Set.centralizer_univ]
      exact Set.isClosed_centralizer _
    have : LocallyCompactSpace (Subgroup.center ((L) (.inr v))) := hc.locallyCompactSpace
    let m : Measure (Subgroup.center ((L) (.inr v))) := Measure.haar
    obtain ⟨p,hp,hmp⟩ := C.normalizedArch v m
    exact ⟨m,p,inferInstance,hp,hmp.1,hmp⟩
  | inl v =>
    let F := (HeightOneSpectrum.adicAbv K v).Completion
    let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) F)) := ms (.inl v)
    have : BorelSpace (Subgroup.center (GeneralLinear (r+1) F)) :=
      inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))
    by_cases hv : v ∈ S₀
    · let a := d ⟨v,hv⟩
      obtain ⟨m,p,hm,hp,hmp⟩ := C.exists_finiteMeasures a
      let m₀ : Measure (Subgroup.center ((L) (.inl v))) := m
      refine ⟨m₀,p,hm,hp,(C.normalizedFinite a hmp).1,?_⟩
      simp only [localPrescription.eq_def,dite_eq_left hv]
      exact hmp
    obtain ⟨a,_⟩ := C.exists_trivial_component v hr
    obtain ⟨m,p,hm,hp,hmp⟩ := C.exists_finiteMeasures a
    have : T2Space (placeCompletion K (.inl v)) := inferInstanceAs (T2Space F)
    have ho : IsOpen ((I) (.inl v) : Set ((L) (.inl v))) :=
      GeneralLinearGroup.isOpen_integralSubgroup _ _ (isOpen_kpNumberFieldIntegralRings _)
    have hc : IsCompact ((I) (.inl v) : Set ((L) (.inl v))) :=
      GeneralLinearGroup.isCompact_integralSubgroup _ _ (isCompact_kpNumberFieldIntegralRings_inl v)
    have hq : (q₀) ≠ 0 := by
      intro h
      have he := Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)
      rw [h,mul_zero] at he
      exact NeZero.ne n he.symm
    let m₀ : Measure (Subgroup.center ((L) (.inl v))) := m
    have : m₀.IsHaarMeasure := hm
    simp only [localPrescription.eq_def, dite_eq_right hv]
    exact normalize_central_level (σ (.inl v)) (C.proj (.inl v)).continuous (q₀) _ ho hc
      (central_pow_integral v _ hq) m₀ p (C.normalizedFinite a hmp).1

/-- Projection agrees with the central power map at every place, and both
central measures give mass one over the linear level almost everywhere. -/
def ProjectedMeasures [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w))) : Prop :=
  (∀ w : V, kpTraceProjectedCentre (σ w) (q₀) (m w) (p w)) ∧
    ∀ᶠ w : V in cofinite, m w {z | z.val ∈ J w} = 1 ∧
      p w {z | projection (σ w) z.val ∈ J w} = 1 ∧
      ∀ z : Subgroup.center ((L) w), z.val ^ (q₀) ∈ J w ↔ z.val ∈ J w

/-- The projection and local matching normalizations can be imposed simultaneously. -/
def PrescribedMeasuresStatement : Prop :=
  ∀ [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))], 0 < r →
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))],
    ∃ (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w))),
      (∀ w, (m w).IsHaarMeasure) ∧ (∀ w, (p w).IsHaarMeasure) ∧
      C.PrescribedMeasures S₀ d m p ∧ C.ProjectedMeasures m p

theorem prescribedMeasures : C.PrescribedMeasuresStatement S₀ d := by
  let := C.topology
  let := C.group
  intro ms ps _ hr _
  choose m p hm hp hpr h using C.exists_localPrescription S₀ d hr
  refine ⟨m,p,hm,hp,⟨?_,fun v => h (.inr v)⟩,hpr,?_⟩
  · intro v
    have hu := h (.inl v.val)
    simp only [localPrescription.eq_def,dite_eq_left v.property] at hu
    exact hu
  have harch : ∀ᶠ w : V in cofinite, w ∉ Set.range Sum.inr := (Set.finite_range _).compl_mem_cofinite
  have hS : ∀ᶠ w : V in cofinite, w ∉ Sum.inl '' (S₀ : Set (Global.FinitePlace K)) :=
    (S₀.finite_toSet.image Sum.inl).compl_mem_cofinite
  filter_upwards [harch,hS,eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w hw hs hJ
  rw [hJ]
  cases w with
  | inr v => exact (hw ⟨v,rfl⟩).elim
  | inl v =>
    have hv : v ∉ S₀ := fun hv => hs ⟨v,hv,rfl⟩
    have hu := h (.inl v)
    simp only [localPrescription.eq_def,dite_eq_right hv] at hu
    refine ⟨hu.1,hu.2,central_pow_integral v _ ?_⟩
    intro hq
    have he := Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)
    rw [hq,mul_zero] at he
    exact NeZero.ne n he.symm

end KPTraceCoverData
end Langlands.KazhdanPatterson
