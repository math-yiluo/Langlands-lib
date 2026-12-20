import Langlands.Covering.KazhdanPatterson.KPRankTwoRationalClassKernel
import Langlands.TraceFormula.TwistedOrbitHomeomorph

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands
open private exists_isCompatible_count_inf from Langlands.TraceFormula.TwistedGeometricSide
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {A G : Type*} [Group A] [Group G] (Γ : Subgroup G) (σ : A →* G)
open Filter
open scoped _root_.Topology
variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Integral of a single ordinary rational class over a window in the rational quotient. -/
def rationalClassPeriod (ν : Measure (LeftQuotient Γ)) (u : G → ℂ)
    (B : Set (LeftQuotient Γ)) (c : ConjClasses A) : ℂ :=
  ∫ q in B, rationalClassKernel Γ σ u c q ∂ν

variable {Γ σ} [T2Space G] [DiscreteTopology Γ] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {ν : Measure (LeftQuotient Γ)} (hi : Function.Injective σ) (hΓ : σ.range = Γ)
  (hν : IsCompatible Γ μ Measure.count ν)
local notation "Z" => twistedCentralizer (MonoidHom.id G)
local notation "O" => twistedOrbitFunction (MonoidHom.id G)

include hi hΓ hν in
/-- On a closed orbit with compact rational centralizer quotient, exhausting the
rational quotient by compact windows recovers the geometric term. -/
theorem tendsto_rationalClassPeriod {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {B : ι → Set (LeftQuotient Γ)} (hc : ∀ i, IsCompact (B i))
    (he : ∀ q, ∀ᶠ i in l, q ∈ B i) (u : C_c(G, ℂ)) (x : A)
    (hcpt : CompactSpace (LeftQuotient (Γ.subgroupOf (Z (σ x)))))
    (hclosed : IsClosed (Set.range fun g => g⁻¹ * σ x * g))
    (d : TwistedGeometricMeasures Γ (MonoidHom.id _) (σ x) μ) :
    Tendsto (fun i => rationalClassPeriod Γ σ ν u (B i) (ConjClasses.mk x)) l (𝓝 (d.term u)) := by
  let a : Γ := ⟨σ x,hΓ ▸ (show σ x ∈ σ.range from ⟨_,rfl⟩)⟩
  let C := Z (σ x)
  let L := Γ ⊓ C
  have hC : IsClosed (C : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have hd := SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›
  let : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp (hd.mono inf_le_left)
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  have hmem : ∀ g, g ∈ C ↔ g⁻¹ * a.val * g = a.val := fun _ => Iff.rfl
  have hsub : ∀ z : C, z ∈ Γ.subgroupOf C ↔ z.val ∈ L :=
    fun z => ⟨fun h => ⟨h,z.property⟩,fun h => h.1⟩
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.rational_compatible.regular
  have hfin : d.rational Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  let f := O (σ x) u
  let v := fun g => u (g⁻¹ * σ x * g)
  have hv : Continuous v := u.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hf₀ : Continuous f := (LeftCosetSpace.continuous_iff C).mpr hv
  have hf := hf₀.measurable
  have hinv : ∀ z : C, ∀ g, v (z.val * g) = v g :=
    fun z g => congrArg u (twistedConj_left_mul (MonoidHom.id G) (σ x) z g)
  obtain ⟨νL,hνL⟩ := exists_isCompatible_count_inf μ Γ C
  let w := descend L v (descend_invariant_of_le (show L ≤ C from inf_le_right) hinv)
  have hw : Integrable w νL := by
    refine (hνL.integrable_descend_iff_of_le hC inf_le_right hsub d.orbital_compatible
      d.rational_compatible hfin v hv.measurable hinv).mpr ?_
    exact @twistedOrbitFunction_integrable_of_isClosed G _ _ (ContinuousMulEquiv.refl G) (σ x)
      _ _ _ _ hclosed (BaseChange.leftQuotientMeasurableSpace C) (BaseChange.leftQuotient_borelSpace _)
      d.orbital d.orbital_compatible.regular.toIsFiniteMeasureOnCompacts u u.continuous u.hasCompactSupport
  have hw' : (∫ q, w q ∂νL) = d.term u := by
    unfold w
    rw [hνL.integral_descend_eq_smul_of_le hC inf_le_right hsub d.orbital_compatible
      d.rational_compatible hfin v hv.measurable hinv, Complex.real_smul]
    rfl
  have hcut (i : ι) : rationalClassPeriod Γ σ ν u (B i) (ConjClasses.mk x) =
      ∫ q, cutoffOrbit Γ C (B i) f q ∂νL := by
    unfold rationalClassPeriod
    rw [rationalClassKernel_eq_series hi hΓ C x hmem u (f := f) (fun _ => rfl)]
    exact (integral_rationalOrbitSeries Γ C hd hν hνL a hmem u (f := f) (fun _ => rfl) (hc i)).2
  simp_rw [hcut, ← hw']
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖w q‖)
    (Eventually.of_forall fun i => (measurable_cutoffOrbit Γ C hd (hc i).measurableSet hf).aestronglyMeasurable)
    (Eventually.of_forall fun i => Eventually.of_forall fun q => ?_) hw.norm
    (Eventually.of_forall fun q => ?_)
  · obtain ⟨g,rfl⟩ := show ∃ g, leftQuotientMap (Γ ⊓ C) g = q from Quotient.exists_rep q
    rw [cutoffOrbit_mk]
    by_cases hg : leftQuotientMap Γ g ∈ B i
    · rw [indicator_of_mem hg]
      exact le_rfl
    · rw [indicator_of_notMem hg, norm_zero]
      exact norm_nonneg _
  · obtain ⟨g,rfl⟩ := show ∃ g, leftQuotientMap (Γ ⊓ C) g = q from Quotient.exists_rep q
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he (leftQuotientMap Γ g)] with i hi'
    rw [cutoffOrbit_mk, indicator_of_mem hi']
    rfl

end Langlands.KazhdanPatterson.RankTwoMoments
