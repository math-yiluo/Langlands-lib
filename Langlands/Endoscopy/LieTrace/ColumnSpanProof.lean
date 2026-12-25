import Langlands.Endoscopy.LieTrace.ColumnSpan
import Langlands.JacquetLanglands.LocalCharacter

/-! The image of a family of distributions from the columns of its Fourier kernel. -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis MeasureTheory Filter
open scoped Topology

universe u v

namespace ColumnSpan
variable {I : Type v}

/-- On a finite dimensional subspace of a product, a linear form is a finite
linear combination of the coordinates. -/
theorem coordinates (A : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ A]
    (l : Module.Dual ℂ (I → ℂ)) :
    ∃ (s : Finset I) (c : I → ℂ), ∀ v ∈ A, l v = ∑ i ∈ s, c i * v i := by
  let p : I → Module.Dual ℂ A := fun i => (LinearMap.proj i).comp A.subtype
  have hm : l.comp A.subtype ∈ Submodule.span ℂ (Set.range p) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro v hv
    have hz : v = 0 := by
      apply Subtype.ext
      funext i
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hv i)
    rw [hz]
    exact (LinearMap.ker _).zero_mem
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  refine ⟨c.support, c, fun v hv => ?_⟩
  change (l.comp A.subtype) ⟨v, hv⟩ = _
  rw [← hc, Finsupp.sum, LinearMap.sum_apply]
  rfl

variable {V : Type u} [AddCommGroup V] [TopologicalSpace V]
    {T : Module.End ℂ (SchwartzBruhat V)} {Q : I → Module.Dual ℂ (SchwartzBruhat V)}

/-- Common periods and finiteness of the restricted rows bound the dimension of
all outputs from tests supported in `K`. -/
theorem finite_image (hT : CommonPeriods T) (hQ : HoweFinite Q) {K : Set V} (hK : IsCompact K) :
    FiniteDimensional ℂ ((SchwartzBruhat.supportedIn K).map ((LinearMap.pi Q).comp T)) := by
  obtain ⟨L, ho, ht⟩ := hT K hK
  let U := latticeInvariantTests L
  let r := fun i => (Q i).comp U.subtype
  let W := Submodule.span ℂ (Set.range r)
  have : FiniteDimensional ℂ W := hQ L ho
  let p : I → W := fun i => ⟨r i, Submodule.subset_span (Set.mem_range_self i)⟩
  let e : Module.Dual ℂ W →ₗ[ℂ] (I → ℂ) := LinearMap.pi fun i => Module.Dual.eval ℂ W (p i)
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range e)
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨(Module.Dual.eval ℂ U ⟨T f, ht f hf⟩).comp W.subtype, rfl⟩

variable [MeasurableSpace V] {μ : Measure V} {R : Set V} {k : V → I → ℂ}

omit [AddCommGroup V] in
/-- The finite coordinate combinations commute with the kernel integral. -/
theorem integral_sum (hk : KernelExpansion μ R T Q k) (f : SchwartzBruhat V)
    (s : Finset I) (c : I → ℂ) :
    (∑ i ∈ s, c i * Q i (T f)) = ∫ z, f z * (∑ i ∈ s, c i * k z i) ∂μ := by
  calc
    _ = ∑ i ∈ s, ∫ z, c i * (f z * k z i) ∂μ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hk.2.2 f i).2, integral_const_mul]
    _ = ∫ z, ∑ i ∈ s, c i * (f z * k z i) ∂μ := by
      exact (integral_finsetSum s (f := fun i z => c i * (f z * k z i))
        fun i _ => (hk.2.2 f i).1.const_mul (c i)).symm
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

variable [T2Space V] [LocallyCompactSpace V] [TotallyDisconnectedSpace V] [BorelSpace V]
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Each regular column at an interior point of a compact set is realized
simultaneously on all rows by a transformed test supported before transform in that set. -/
theorem column_mem (hT : CommonPeriods T) (hQ : HoweFinite Q) (hk : KernelExpansion μ R T Q k)
    {K : Set V} (hK : IsCompact K) {z : V} (hz : z ∈ R) (hzK : K ∈ 𝓝 z) :
    k z ∈ (SchwartzBruhat.supportedIn K).map ((LinearMap.pi Q).comp T) := by
  let A := (SchwartzBruhat.supportedIn K).map ((LinearMap.pi Q).comp T)
  have : FiniteDimensional ℂ A := finite_image hT hQ hK
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A _).mp
  intro l hl
  obtain ⟨s, c, hc⟩ := coordinates (A ⊔ Submodule.span ℂ {k z}) l
  have he : ∀ᶠ y in 𝓝 z, ∀ i ∈ s, k y i = k z i :=
    (eventually_all_finset s).2 fun i _ => hk.2.1 z hz i
  obtain ⟨U, hu, ho, hzu⟩ := mem_nhds_iff.mp (inter_mem hzK he)
  obtain ⟨C, hC, hCo, hzc, hcu⟩ := JacquetLanglands.exists_isCompact_isClopen_subset ho hzu
  let f := Hecke.TestFunction.characteristic hCo hC
  have hf : f ∈ SchwartzBruhat.supportedIn K := by
    change Function.support (f : V → ℂ) ⊆ K
    rw [Hecke.TestFunction.support_characteristic hCo hC]
    exact hcu.trans (hu.trans Set.inter_subset_left)
  have hm : LinearMap.pi Q (T f) ∈ A := ⟨f, hf, rfl⟩
  have hz' : k z ∈ A ⊔ Submodule.span ℂ {k z} :=
    Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have heq : (∫ y, f y ∂μ) * l (k z) = 0 := by
    calc
      _ = ∫ y, f y * l (k z) ∂μ := (integral_mul_const _ _).symm
      _ = ∫ y, f y * (∑ i ∈ s, c i * k y i) ∂μ := by
        rw [hc _ hz']
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        by_cases hy : y ∈ C
        · exact congrArg (f y * ·) (Finset.sum_congr rfl fun i hi =>
            congrArg (c i * ·) ((hu (hcu hy)).2 i hi).symm)
        · have hy' : f y = 0 := Set.indicator_of_notMem hy _
          rw [hy', zero_mul, zero_mul]
      _ = ∑ i ∈ s, c i * Q i (T f) := (integral_sum hk f s c).symm
      _ = l (LinearMap.pi Q (T f)) := (hc _ (Submodule.mem_sup_left hm)).symm
      _ = 0 := (A.mem_dualAnnihilator l).mp hl _ hm
  apply (mul_eq_zero.mp heq).resolve_left
  change (∫ y, C.indicator (fun _ => (1 : ℂ)) y ∂μ) ≠ 0
  rw [integral_indicator_const _ hCo.isClosed.measurableSet, Measure.real]
  have hp := ENNReal.toReal_pos (hCo.isOpen.measure_pos μ ⟨z, hzc⟩).ne' hC.measure_lt_top.ne
  simpa using Complex.ofReal_ne_zero.mpr hp.ne'

end ColumnSpan

/-- The full image of the original tests is the span of regular kernel columns. -/
theorem columnSpan : ColumnSpanStatement.{u, v} := by
  intro V _ _ _ _ _ _ _ I μ _ _ R T Q k hs hT hQ hk
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨f, rfl⟩ := hs g
    let K := Function.support (f : V → ℂ)
    have hK : IsCompact K := Hecke.TestFunction.isCompact_support f
    have ho : IsOpen K := (Hecke.TestFunction.isClopen_support f).isOpen
    let A := (SchwartzBruhat.supportedIn K).map ((LinearMap.pi Q).comp T)
    have : FiniteDimensional ℂ A := ColumnSpan.finite_image hT hQ hK
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro l hl
    obtain ⟨s, c, hc⟩ := ColumnSpan.coordinates A l
    have hm : LinearMap.pi Q (T f) ∈ A := ⟨f, fun _ hx => hx, rfl⟩
    rw [hc _ hm]
    change (∑ i ∈ s, c i * Q i (T f)) = 0
    rw [ColumnSpan.integral_sum hk]
    apply integral_eq_zero_of_ae
    filter_upwards [hk.1] with z hz
    by_cases hf : f z = 0
    · exact mul_eq_zero_of_left hf _
    · have hmz : k z ∈ A := ColumnSpan.column_mem hT hQ hk hK hz (ho.mem_nhds hf)
      have hlz := ((Submodule.span ℂ (k '' R)).mem_dualAnnihilator l).mp hl (k z)
        (Submodule.subset_span (Set.mem_image_of_mem k hz))
      exact mul_eq_zero_of_right _ ((hc _ hmz).symm.trans hlz)
  · apply Submodule.span_le.mpr
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨K, hK, ho, hzK, _⟩ :=
      JacquetLanglands.exists_isCompact_isClopen_subset isOpen_univ (Set.mem_univ z)
    obtain ⟨f, _, hf⟩ := ColumnSpan.column_mem hT hQ hk hK hz (ho.isOpen.mem_nhds hzK)
    exact ⟨T f, hf⟩

end Langlands.Endoscopy.LieTrace
