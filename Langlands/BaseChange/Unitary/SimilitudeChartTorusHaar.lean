import Langlands.BaseChange.Unitary.SimilitudeLocalConjugacy
import Langlands.LocalField.RingHomContinuity
import Langlands.BaseChange.Unitary.SimilitudeChartCoefficients

/-! # Normalized Haar measures on the chart tori

See `SimilitudeChartTorusHaar.md`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology ValuativeRel TopologicalSpace
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

section Order

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A nonzero element of a nonarchimedean local field has normalized order zero exactly when
its valuation is one. -/
theorem ofInstances_ord_eq_zero_iff {x : K} (hx : x ≠ 0) :
    (LocalFieldData.ofInstances K).ord x = 0 ↔ valuation K x = 1 := by
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K
  change -WithZero.log (e (valuation K x)) = 0 ↔ _
  rw [neg_eq_zero]
  constructor
  · intro h
    apply e.injective
    rw [map_one]
    have hz : e (valuation K x) ≠ 0 :=
      (map_ne_zero e).mpr ((valuation K).ne_zero_iff.mpr hx)
    simpa [h] using (WithZero.exp_log hz).symm
  · intro h
    rw [h, map_one, WithZero.log_one]

end Order

section Chart

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Fintype I] [Nonempty I] in
/-- The torus points of the ordinary product level form the product of the torus levels. -/
theorem comap_K₀_eq_pi :
    ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) =
      Set.univ.pi fun i => ((D.relative i).base.torusLevel.subgroup : Set (D.relative i).base.T) := by
  ext t
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

omit [Fintype I] [Nonempty I] in
theorem comap_Kₑ_eq_pi :
    ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) =
      Set.univ.pi fun i =>
        ((D.relative i).upper.torusLevel.subgroup : Set (D.relative i).upper.T) := by
  ext t
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

omit [Fintype I] [Nonempty I] in
theorem isCompact_comap_K₀ : IsCompact ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) := by
  rw [comap_K₀_eq_pi]
  exact isCompact_univ_pi fun i => (D.relative i).base.torusLevel.isCompact

omit [Fintype I] [Nonempty I] in
theorem isCompact_comap_Kₑ : IsCompact ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) := by
  rw [comap_Kₑ_eq_pi]
  exact isCompact_univ_pi fun i => (D.relative i).upper.torusLevel.isCompact

omit [Nonempty I] in
theorem isOpen_comap_K₀ : IsOpen ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) := by
  rw [comap_K₀_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    (D.relative i).base.torusLevel.openSubgroup.isOpen

omit [Nonempty I] in
theorem isOpen_comap_Kₑ : IsOpen ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) := by
  rw [comap_Kₑ_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    (D.relative i).upper.torusLevel.openSubgroup.isOpen

/-- The multiplier coordinates of torus points, as elements of the fields. -/
def torusMultiplier₀ (t : D.T₀) : ∀ i, F i :=
  fun i => ((D.relative i).base.multiplier (t i).val : F i)

def torusMultiplierₑ (t : D.Tₑ) : ∀ i, (D.relative i).extension.L :=
  fun i => ((D.relative i).upper.multiplier (t i).val : (D.relative i).extension.L)

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem continuous_torusMultiplier₀ : Continuous D.torusMultiplier₀ :=
  continuous_pi fun i => Units.continuous_val.comp
    (((D.relative i).base.continuous_multiplier.comp continuous_subtype_val).comp
      (continuous_apply i))

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem continuous_torusMultiplierₑ : Continuous D.torusMultiplierₑ :=
  continuous_pi fun i => Units.continuous_val.comp
    (((D.relative i).upper.continuous_multiplier.comp continuous_subtype_val).comp
      (continuous_apply i))

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem ν₀_torusι₀_apply (t : D.T₀) (i : I) :
    ((D.ν₀ (D.torusι₀ t) i : (F i)ˣ) : F i) = D.torusMultiplier₀ t i := rfl

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem νₑ_torusιₑ_apply (t : D.Tₑ) (i : I) :
    ((D.νₑ (D.torusιₑ t) i : (D.relative i).extension.Lˣ) : (D.relative i).extension.L) =
      D.torusMultiplierₑ t i := rfl

/-- The coordinate ring homomorphisms of the extension scalars. -/
def scalarRingHomₑ (i : I) : D.extension.L →+* (D.relative i).extension.L :=
  (D.tensor i).toRingHom.comp
    (Algebra.TensorProduct.includeRight :
      D.extension.L →ₐ[F₀] F i ⊗[F₀] D.extension.L).toRingHom

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem scalarsₑ_apply (s : D.extension.Lˣ) (i : I) :
    ((D.scalarsₑ s i : (D.relative i).extension.Lˣ) : (D.relative i).extension.L) =
      D.scalarRingHomₑ i s := rfl

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem scalarRingHomₑ_injective (i : I) : Function.Injective (D.scalarRingHomₑ i) :=
  (D.tensor i).injective.comp
    (Algebra.TensorProduct.includeRight_injective (algebraMap F₀ (F i)).injective)

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem continuous_scalarRingHomₑ (i : I) : Continuous (D.scalarRingHomₑ i) :=
  LocalFieldRingHom.continuous_ringHom_pi (D.scalarRingHomₑ i)

/-- A coordinate of a unit of a product of fields is nonzero. -/
theorem pi_units_apply_ne_zero {J : Type*} {B : J → Type*} [∀ j, Field (B j)]
    (u : (∀ j, B j)ˣ) (j : J) : (u : ∀ j, B j) j ≠ 0 := by
  intro h
  have h1 := congrFun u.mul_inv j
  rw [Pi.mul_apply, h, zero_mul, Pi.one_apply] at h1
  exact zero_ne_one h1

omit [Fintype I] in
/-- On the torus level, the ordinary chart torus is cut out by a closed condition. -/
theorem exists_isClosed_inter_chartTorus₀ (c : ChartMultiplierConstraint) :
    ∃ Z : Set D.T₀, IsClosed Z ∧
      ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) ∩ (D.chartTorus₀ c : Set D.T₀) =
        ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) ∩ Z := by
  cases c with
  | one =>
    refine ⟨D.torusMultiplier₀ ⁻¹' {1},
      isClosed_singleton.preimage D.continuous_torusMultiplier₀, ?_⟩
    congr 1
    ext t
    change D.ν₀ (D.torusι₀ t) ∈ (⊥ : Subgroup D.A₀) ↔ D.torusMultiplier₀ t = 1
    rw [Subgroup.mem_bot]
    constructor
    · intro h
      funext i
      rw [← ν₀_torusι₀_apply, h]
      rfl
    · intro h
      funext i
      apply Units.ext
      rw [ν₀_torusι₀_apply, h]
      rfl
  | common =>
    let i₀ : I := Classical.arbitrary I
    let φ : F₀ → ∀ i, F i := fun a i => algebraMap F₀ (F i) a
    have hφ : Continuous φ := continuous_pi fun i =>
      LocalFieldRingHom.continuous_ringHom (algebraMap F₀ (F i))
    have hZ : IsCompact (φ '' {a | valuation F₀ a ≤ 1}) :=
      (IsNonarchimedeanLocalField.isCompact_closedBall F₀ 1).image hφ
    refine ⟨D.torusMultiplier₀ ⁻¹' (φ '' {a | valuation F₀ a ≤ 1}),
      hZ.isClosed.preimage D.continuous_torusMultiplier₀, ?_⟩
    ext t
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage]
    refine and_congr_right fun hU => ?_
    change D.ν₀ (D.torusι₀ t) ∈ D.scalars₀.range ↔ _
    constructor
    · rintro ⟨a, ha⟩
      have hord := congrFun (D.multiplierOrd₀_ν₀_of_mem_K hU) i₀
      rw [← ha] at hord
      have hv : valuation (F i₀) (algebraMap F₀ (F i₀) a) = 1 :=
        (ofInstances_ord_eq_zero_iff ((map_ne_zero _).mpr a.ne_zero)).mp hord
      refine ⟨a, LocalFieldRingHom.valuation_le_one_of_map (algebraMap F₀ (F i₀)) hv.le, ?_⟩
      funext i
      rw [← ν₀_torusι₀_apply, ← ha]
      rfl
    · rintro ⟨a, -, ha⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        have h1 : (0 : F i₀) = D.torusMultiplier₀ t i₀ := by
          rw [← ha]
          exact (map_zero (algebraMap F₀ (F i₀))).symm
        rw [← ν₀_torusι₀_apply] at h1
        exact (D.ν₀ (D.torusι₀ t) i₀).ne_zero h1.symm
      refine ⟨Units.mk0 a ha0, ?_⟩
      funext i
      apply Units.ext
      rw [ν₀_torusι₀_apply, ← ha]
      rfl

omit [Fintype I] in
/-- On the torus level, the extension chart torus is cut out by a closed condition. -/
theorem exists_isClosed_inter_chartTorusₑ (c : ChartMultiplierConstraint) :
    ∃ Z : Set D.Tₑ, IsClosed Z ∧
      ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) ∩ (D.chartTorusₑ c : Set D.Tₑ) =
        ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) ∩ Z := by
  classical
  cases c with
  | one =>
    refine ⟨D.torusMultiplierₑ ⁻¹' {1},
      isClosed_singleton.preimage D.continuous_torusMultiplierₑ, ?_⟩
    congr 1
    ext t
    change D.νₑ (D.torusιₑ t) ∈ (⊥ : Subgroup D.Aₑ) ↔ D.torusMultiplierₑ t = 1
    rw [Subgroup.mem_bot]
    constructor
    · intro h
      funext i
      rw [← νₑ_torusιₑ_apply, h]
      rfl
    · intro h
      funext i
      apply Units.ext
      rw [νₑ_torusιₑ_apply, h]
      rfl
  | common =>
    let i₀ : I := Classical.arbitrary I
    let φ : D.extension.L → ∀ i, (D.relative i).extension.L := fun a i => D.scalarRingHomₑ i a
    have hφ : Continuous φ := continuous_pi fun i => D.continuous_scalarRingHomₑ i
    let B₁ : Set D.extension.L :=
      Set.univ.pi fun j => {x | valuation (D.extension.B j) x ≤ 1}
    have hB : IsCompact B₁ := isCompact_univ_pi fun j =>
      IsNonarchimedeanLocalField.isCompact_closedBall (D.extension.B j) 1
    refine ⟨D.torusMultiplierₑ ⁻¹' (φ '' B₁),
      (hB.image hφ).isClosed.preimage D.continuous_torusMultiplierₑ, ?_⟩
    ext t
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage]
    refine and_congr_right fun hU => ?_
    change D.νₑ (D.torusιₑ t) ∈ D.scalarsₑ.range ↔ _
    constructor
    · rintro ⟨s, hs⟩
      have hv (k : (D.relative i₀).extension.I) :
          valuation _ (D.scalarRingHomₑ i₀ s k) ≤ 1 := by
        have hord := congrFun (congrFun (D.multiplierOrdₑ_νₑ_of_mem_K hU) i₀) k
        rw [← hs] at hord
        have hne : D.scalarRingHomₑ i₀ s k ≠ 0 := pi_units_apply_ne_zero (D.scalarsₑ s i₀) k
        exact ((ofInstances_ord_eq_zero_iff hne).mp hord).le
      refine ⟨s, fun j _ => LocalFieldRingHom.valuation_le_one_of_injective_pi
        (D.scalarRingHomₑ i₀) (D.scalarRingHomₑ_injective i₀) hv j, ?_⟩
      funext i
      rw [← νₑ_torusιₑ_apply, ← hs]
      rfl
    · rintro ⟨a, -, ha⟩
      have ha0 (j : D.extension.I) : a j ≠ 0 := by
        intro h0
        have hsingle : a * Pi.single j 1 = 0 := by
          funext k
          by_cases hk : k = j
          · subst hk
            simp [h0]
          · simp [hk]
        have h1 := congrArg (D.scalarRingHomₑ i₀) hsingle
        rw [map_mul, map_zero] at h1
        have h2 : D.scalarRingHomₑ i₀ a = D.torusMultiplierₑ t i₀ := congrFun ha i₀
        rw [h2, ← νₑ_torusιₑ_apply, Units.mul_right_eq_zero] at h1
        have h4 : (Pi.single j 1 : D.extension.L) = 0 :=
          D.scalarRingHomₑ_injective i₀ (h1.trans (map_zero _).symm)
        have h5 := congrFun h4 j
        simp at h5
      have hu : IsUnit a := Pi.isUnit_iff.mpr fun j => (ha0 j).isUnit
      refine ⟨hu.unit, ?_⟩
      funext i
      apply Units.ext
      rw [scalarsₑ_apply, νₑ_torusιₑ_apply, ← ha]
      rfl

omit [Fintype I] in
/-- The ordinary chart torus level is compact. -/
theorem isCompact_chartTorusLevel₀ (c : ChartMultiplierConstraint) :
    IsCompact (D.chartTorusLevel₀ c).carrier := by
  rw [Subtype.isCompact_iff]
  obtain ⟨Z, hZ, he⟩ := D.exists_isClosed_inter_chartTorus₀ c
  have himage : Subtype.val ''
      (D.chartTorusLevel₀ c).carrier =
      ((D.K₀.comap D.torusι₀ : Subgroup D.T₀) : Set D.T₀) ∩ (D.chartTorus₀ c : Set D.T₀) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.property⟩
    · rintro ⟨hU, hC⟩
      exact ⟨⟨t, hC⟩, hU, rfl⟩
  rw [himage, he]
  exact D.isCompact_comap_K₀.inter_right hZ

omit [Nonempty I] in
/-- The ordinary chart torus level is open. -/
theorem isOpen_chartTorusLevel₀ (c : ChartMultiplierConstraint) :
    IsOpen (D.chartTorusLevel₀ c).carrier :=
  D.isOpen_comap_K₀.preimage continuous_subtype_val

/-- The ordinary chart torus level, as a compact set with nonempty interior. -/
def chartTorusLevelCompacts₀ (c : ChartMultiplierConstraint) :
    PositiveCompacts (D.chartTorus₀ c) where
  carrier := (D.chartTorusLevel₀ c).carrier
  isCompact' := D.isCompact_chartTorusLevel₀ c
  interior_nonempty' := by
    rw [(D.isOpen_chartTorusLevel₀ c).interior_eq]
    exact ⟨1, (D.chartTorusLevel₀ c).one_mem⟩

omit [Nonempty I] in
/-- The Borel structure of the ordinary product torus. -/
theorem borelSpace_T₀ : BorelSpace D.T₀ := by
  have (i : I) : SecondCountableTopology (D.relative i).base.T := by
    let := (D.relative i).base.secondCountableTopology_G
    exact IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

omit [Nonempty I] in
theorem borelSpace_chartTorus₀ (c : ChartMultiplierConstraint) :
    BorelSpace (D.chartTorus₀ c) := by
  have := D.borelSpace_T₀
  infer_instance

/-- The Haar measure on the ordinary chart torus giving the chart torus level volume one. -/
def chartTorusHaar₀ (c : ChartMultiplierConstraint) : Measure (D.chartTorus₀ c) :=
  have := D.borelSpace_chartTorus₀ c
  Measure.haarMeasure (D.chartTorusLevelCompacts₀ c)

theorem isHaarMeasure_chartTorusHaar₀ (c : ChartMultiplierConstraint) :
    (D.chartTorusHaar₀ c).IsHaarMeasure := by
  have := D.borelSpace_chartTorus₀ c
  exact Measure.isHaarMeasure_haarMeasure _

theorem chartTorusHaar₀_level (c : ChartMultiplierConstraint) :
    D.chartTorusHaar₀ c (D.chartTorusLevel₀ c).carrier = 1 := by
  have := D.borelSpace_chartTorus₀ c
  exact Measure.haarMeasure_self

omit [Fintype I] in
/-- The extension chart torus level is compact. -/
theorem isCompact_chartTorusLevelₑ (c : ChartMultiplierConstraint) :
    IsCompact (D.chartTorusLevelₑ c).carrier := by
  rw [Subtype.isCompact_iff]
  obtain ⟨Z, hZ, he⟩ := D.exists_isClosed_inter_chartTorusₑ c
  have himage : Subtype.val ''
      (D.chartTorusLevelₑ c).carrier =
      ((D.Kₑ.comap D.torusιₑ : Subgroup D.Tₑ) : Set D.Tₑ) ∩ (D.chartTorusₑ c : Set D.Tₑ) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.property⟩
    · rintro ⟨hU, hC⟩
      exact ⟨⟨t, hC⟩, hU, rfl⟩
  rw [himage, he]
  exact D.isCompact_comap_Kₑ.inter_right hZ

omit [Nonempty I] in
/-- The extension chart torus level is open. -/
theorem isOpen_chartTorusLevelₑ (c : ChartMultiplierConstraint) :
    IsOpen (D.chartTorusLevelₑ c).carrier :=
  D.isOpen_comap_Kₑ.preimage continuous_subtype_val

/-- The extension chart torus level, as a compact set with nonempty interior. -/
def chartTorusLevelCompactsₑ (c : ChartMultiplierConstraint) :
    PositiveCompacts (D.chartTorusₑ c) where
  carrier := (D.chartTorusLevelₑ c).carrier
  isCompact' := D.isCompact_chartTorusLevelₑ c
  interior_nonempty' := by
    rw [(D.isOpen_chartTorusLevelₑ c).interior_eq]
    exact ⟨1, (D.chartTorusLevelₑ c).one_mem⟩

omit [Nonempty I] in
/-- The Borel structure of the extension product torus. -/
theorem borelSpace_Tₑ : BorelSpace D.Tₑ := by
  have (i : I) : SecondCountableTopology (D.relative i).upper.T := by
    let := (D.relative i).upper.secondCountableTopology_G
    exact IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

omit [Nonempty I] in
theorem borelSpace_chartTorusₑ (c : ChartMultiplierConstraint) :
    BorelSpace (D.chartTorusₑ c) := by
  have := D.borelSpace_Tₑ
  infer_instance

/-- The Haar measure on the extension chart torus giving the chart torus level volume one. -/
def chartTorusHaarₑ (c : ChartMultiplierConstraint) : Measure (D.chartTorusₑ c) :=
  have := D.borelSpace_chartTorusₑ c
  Measure.haarMeasure (D.chartTorusLevelCompactsₑ c)

theorem isHaarMeasure_chartTorusHaarₑ (c : ChartMultiplierConstraint) :
    (D.chartTorusHaarₑ c).IsHaarMeasure := by
  have := D.borelSpace_chartTorusₑ c
  exact Measure.isHaarMeasure_haarMeasure _

theorem chartTorusHaarₑ_level (c : ChartMultiplierConstraint) :
    D.chartTorusHaarₑ c (D.chartTorusLevelₑ c).carrier = 1 := by
  have := D.borelSpace_chartTorusₑ c
  exact Measure.haarMeasure_self

/-- The chart tori carry Haar measures giving the chart torus levels volume one. -/
theorem exists_chartTorusHaar (c : ChartMultiplierConstraint) :
    ∃ (μ₀ : Measure (D.chartTorus₀ c)) (μₑ : Measure (D.chartTorusₑ c)),
      μ₀.IsHaarMeasure ∧ μₑ.IsHaarMeasure ∧
      μ₀ (D.chartTorusLevel₀ c).carrier = 1 ∧ μₑ (D.chartTorusLevelₑ c).carrier = 1 :=
  ⟨D.chartTorusHaar₀ c, D.chartTorusHaarₑ c, D.isHaarMeasure_chartTorusHaar₀ c,
    D.isHaarMeasure_chartTorusHaarₑ c, D.chartTorusHaar₀_level c, D.chartTorusHaarₑ_level c⟩

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
