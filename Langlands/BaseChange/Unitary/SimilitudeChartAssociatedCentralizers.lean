import Langlands.BaseChange.Unitary.SimilitudeChartTorusHaar
import Langlands.BaseChange.Unitary.SimilitudeChartNormFibre
import Langlands.BaseChange.Unitary.SimilitudeChartFixedMultipliers
import Langlands.BaseChange.Unitary.SimilitudeChartSpherical
import Langlands.BaseChange.Unitary.SimilitudeChartCoefficients
import Langlands.BaseChange.RegularTransferMeasures
import Langlands.TraceFormula.PiQuotientMeasure
import Langlands.Representation.Aubert.CorrectedOrbitCutIntegrals

/-! # Associated regular centralizers of the chart products

See `SimilitudeChartAssociatedCentralizers.md`.
-/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

open Langlands.TraceFormula
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

/-- A family of continuous group isomorphisms gives an isomorphism of the products. -/
def piContinuousMulEquiv {ι : Type*} {G H : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)] (e : ∀ i, G i ≃ₜ* H i) :
    (∀ i, G i) ≃ₜ* ∀ i, H i where
  toMulEquiv := MulEquiv.piCongrRight fun i => (e i).toMulEquiv
  continuous_toFun := continuous_pi fun i => (e i).continuous.comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i => (e i).symm.continuous.comp (continuous_apply i)

theorem piContinuousMulEquiv_apply {ι : Type*} {G H : ι → Type*} [∀ i, Group (G i)]
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (H i)]
    (e : ∀ i, G i ≃ₜ* H i) (x : ∀ i, G i) (i : ι) :
    piContinuousMulEquiv e x i = e i (x i) := rfl

section SubgroupMeasureTransport

open MeasureTheory Langlands.QuotientIntegration

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {T T' : Type*} [Group T] [Group T'] [TopologicalSpace T] [TopologicalSpace T']
  [IsTopologicalGroup T] [IsTopologicalGroup T'] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace T'] [BorelSpace T']

/-- A continuous isomorphism carrying a measure to a measure and a closed subgroup
onto a closed subgroup carries every compatible Haar measure of the first subgroup
to the compatible Haar measure of the second, as soon as the two quotient measures
give mass one to corresponding measurable sets. -/
theorem measurePreserving_subgroupContinuousMulEquiv_of_isCompatible
    [LocallyCompactSpace T'] [SecondCountableTopology T']
    (e : T ≃ₜ* T') {μ : Measure T} {μ' : Measure T'} (he : MeasurePreserving e μ μ')
    {H : Subgroup T} {H' : Subgroup T'} (hH' : IsClosed (H' : Set T'))
    (heH : ∀ x, e x ∈ H' ↔ x ∈ H)
    {μH : Measure H} {μH' : Measure H'} [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    [μH'.IsHaarMeasure] [μH'.IsMulRightInvariant]
    {ν : Measure (LeftQuotient H)} {ν' : Measure (LeftQuotient H')}
    (hc : IsCompatible H μ μH ν) (hc' : IsCompatible H' μ' μH' ν')
    {W : Set (LeftQuotient H)} {W' : Set (LeftQuotient H')} (hW' : MeasurableSet W')
    (hWW' : leftQuotientHomeomorph e H H' heH ⁻¹' W' = W) (hν : ν W = 1) (hν' : ν' W' = 1) :
    MeasurePreserving (subgroupContinuousMulEquiv e H H' heH) μH μH' := by
  let eH := subgroupContinuousMulEquiv e H H' heH
  let eQ := leftQuotientHomeomorph e H H' heH
  have : LocallyCompactSpace H' := hH'.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H' :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : (Measure.map eH μH).IsMulRightInvariant := isMulRightInvariant_map eH μH
  have : (Measure.map eH μH).IsHaarMeasure := eH.isHaarMeasure_map μH
  have hmap : IsCompatible H' (Measure.map e μ) (Measure.map eH μH) (Measure.map eQ ν) :=
    isCompatible_map_equiv e H H' eH (fun _ => rfl) eQ (fun _ => rfl) μ μH ν hc
  obtain ⟨b, -, hb⟩ := exists_eq_smul_of_isMulRightInvariant (Measure.map eH μH) μH'
  have hsmul := hmap.smul_eq_smul hH' hc' (a := 1) (b := b)
    (by rw [one_smul, he.map_eq]) hb
  have hW := congrArg (fun m : Measure (LeftQuotient H') => m W') hsmul
  simp only [one_smul, Measure.smul_apply, Measure.map_apply eQ.continuous.measurable hW',
    hν'] at hW
  rw [show ⇑eQ ⁻¹' W' = W from hWW', hν, ENNReal.smul_def, smul_eq_mul, mul_one,
    ENNReal.coe_eq_one] at hW
  have hb1 : b = 1 := hW
  refine ⟨eH.continuous.measurable, ?_⟩
  rw [hb, hb1, one_smul]

omit [MeasurableSpace T] [BorelSpace T] in
/-- A subgroup meeting an open subgroup in a closed set is closed. -/
theorem isClosed_of_isClosed_inf_of_isOpen {H U : Subgroup T} (hU : IsOpen (U : Set T))
    (h : IsClosed ((H ⊓ U : Subgroup T) : Set T)) : IsClosed (H : Set T) := by
  refine closure_subset_iff_isClosed.mp fun g hg => ?_
  have ho : IsOpen ((fun y => g⁻¹ * y) ⁻¹' (U : Set T)) :=
    hU.preimage (continuous_const.mul continuous_id)
  obtain ⟨h₁, hh₁U, hh₁H⟩ := mem_closure_iff.mp hg _ ho (by simp)
  have hU' : h₁⁻¹ * g ∈ U := by
    have := U.inv_mem hh₁U
    simpa using this
  have hcl : h₁⁻¹ * g ∈ closure (H : Set T) := by
    have hc := (Homeomorph.mulLeft h₁⁻¹).image_closure (H : Set T)
    have hmem : h₁⁻¹ * g ∈ (Homeomorph.mulLeft h₁⁻¹) '' closure (H : Set T) := ⟨g, hg, rfl⟩
    rw [hc] at hmem
    have himg : (Homeomorph.mulLeft h₁⁻¹) '' (H : Set T) = H := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact H.mul_mem (H.inv_mem hh₁H) hz
      · intro hy
        exact ⟨h₁ * y, H.mul_mem hh₁H hy, by simp⟩
    rwa [himg] at hmem
  have hHU : h₁⁻¹ * g ∈ closure ((H : Set T) ∩ U) := hU.closure_inter ⟨hcl, hU'⟩
  rw [show (H : Set T) ∩ U = ((H ⊓ U : Subgroup T) : Set T) from rfl, h.closure_eq] at hHU
  simpa using H.mul_mem hh₁H hHU.1

end SubgroupMeasureTransport

section ChartUnitSet

open MeasureTheory Langlands.BaseChange Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A]

/-- A multiplier class lies in the image of a subgroup exactly when the multiplier is a
multiplier of the subgroup up to the constraint. -/
theorem chartMultiplierProjection_mem_map_iff (ν : P →* A) (C : Subgroup A) (K : Subgroup P)
    (x : P) :
    chartMultiplierProjection ν C x ∈ K.map (chartMultiplierProjection ν C) ↔
      ∃ k ∈ K, (ν k)⁻¹ * ν x ∈ C := by
  simp only [Subgroup.mem_map, chartMultiplierProjection, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply, QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul,
    Subgroup.coe_inv, MonoidHom.coe_rangeRestrict]

/-- The classes of the intersection quotient whose multiplier class is a unit class. -/
def chartUnitSet (ν : P →* A) (C : Subgroup A) (K T : Subgroup P) :
    Set (LeftQuotient ((C.comap ν).subgroupOf T)) :=
  {q | ∃ t : T, leftQuotientMap _ t = q ∧
    chartMultiplierProjection ν C t.val ∈ K.map (chartMultiplierProjection ν C)}

theorem leftQuotientMap_mem_chartUnitSet_iff (ν : P →* A) (C : Subgroup A) (K T : Subgroup P)
    (t : T) :
    leftQuotientMap ((C.comap ν).subgroupOf T) t ∈ chartUnitSet ν C K T ↔
      chartMultiplierProjection ν C t.val ∈ K.map (chartMultiplierProjection ν C) := by
  constructor
  · rintro ⟨t', ht', hp⟩
    have hrel : t * t'⁻¹ ∈ (C.comap ν).subgroupOf T :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact ht')
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap] at hrel
    obtain ⟨k, hk, hkC⟩ := (chartMultiplierProjection_mem_map_iff ν C K _).mp hp
    refine (chartMultiplierProjection_mem_map_iff ν C K _).mpr ⟨k, hk, ?_⟩
    have := C.mul_mem hkC hrel
    simpa [mul_comm, mul_assoc, mul_left_comm] using this
  · intro h
    exact ⟨t, rfl, h⟩

variable [TopologicalSpace P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace A] [IsTopologicalGroup A]

private local instance (ν : P →* A) (C : Subgroup A) : MeasurableSpace (ChartMultiplierQuotient ν C) :=
  borel _

private local instance (ν : P →* A) (C : Subgroup A) : BorelSpace (ChartMultiplierQuotient ν C) :=
  ⟨rfl⟩

omit [TopologicalSpace P] [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P] in
/-- If the multipliers of a subgroup form an open set, so do their classes. -/
theorem isOpen_map_chartMultiplierProjection (ν : P →* A) (C : Subgroup A) (K : Subgroup P)
    (hK : IsOpen ((K.map ν : Subgroup A) : Set A)) :
    IsOpen ((K.map (chartMultiplierProjection ν C) : Subgroup _) :
      Set (ChartMultiplierQuotient ν C)) := by
  have hset : ((K.map (chartMultiplierProjection ν C) : Subgroup _) :
      Set (ChartMultiplierQuotient ν C)) =
      ((↑) : ν.range → ChartMultiplierQuotient ν C) ''
        (Subtype.val ⁻¹' ((K.map ν : Subgroup A) : Set A)) := by
    ext q
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨ν.rangeRestrict k, ⟨k, hk, rfl⟩, rfl⟩
    · rintro ⟨b, ⟨k, hk, hkb⟩, rfl⟩
      refine ⟨k, hk, ?_⟩
      change ((ν.rangeRestrict k : ν.range) : ChartMultiplierQuotient ν C) = b
      congr 1
      exact Subtype.ext hkb
  rw [hset]
  exact QuotientGroup.isOpenMap_coe _ (hK.preimage continuous_subtype_val)

/-- The unit set of the intersection quotient is measurable of mass one. -/
theorem ChartOrbitalDisintegration.chartUnitSet_spec {ν : P →* A} {C : Subgroup A}
    {K : Subgroup P} {τ : P →* P} {x : P} {μP : Measure P}
    {μT : Measure (twistedCentralizer τ x)}
    (M : ChartOrbitalDisintegration ν C K τ x μP μT)
    (hK : IsOpen ((K.map ν : Subgroup A) : Set A)) :
    MeasurableSet (chartUnitSet ν C K (twistedCentralizer τ x)) ∧
      M.intersectionQuotient (chartUnitSet ν C K (twistedCentralizer τ x)) = 1 := by
  obtain ⟨e, he, hmp⟩ := M.intersection_transport
  let U : Set ((twistedCentralizer τ x).map (chartMultiplierProjection ν C)) :=
    Subtype.val ⁻¹' ((K.map (chartMultiplierProjection ν C) : Subgroup _) :
      Set (ChartMultiplierQuotient ν C))
  have hU : MeasurableSet U :=
    ((isOpen_map_chartMultiplierProjection ν C K hK).preimage continuous_subtype_val).measurableSet
  have hW : chartUnitSet ν C K (twistedCentralizer τ x) = e ⁻¹' U := by
    ext q
    induction q using Quotient.inductionOn with
    | h t =>
      have h1 := leftQuotientMap_mem_chartUnitSet_iff ν C K (twistedCentralizer τ x) t
      refine h1.trans ?_
      rw [← he t]
      rfl
  rw [hW]
  refine ⟨hmp.measurable hU, ?_⟩
  rw [hmp.measure_preimage hU.nullMeasurableSet]
  exact M.imageUnit_volume

end ChartUnitSet

section ValuationOne

open ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]

/-- In a valuative topology the elements of valuation one form an open set. -/
theorem isOpen_setOf_valuation_eq_one : IsOpen {x : K | valuation K x = 1} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  refine IsValuativeTopology.mem_nhds_iff'.mpr ⟨1, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_one] at hx hz ⊢
  have h := Valuation.map_add_eq_of_lt_left (valuation K) (x := x) (y := z - x)
    (by rw [hx]; exact hz)
  rwa [add_sub_cancel, hx] at h

end ValuationOne

namespace UnramifiedEtaleCoordinates

variable {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] (E : UnramifiedEtaleCoordinates K)

/-- The units of order zero form an open subgroup. -/
theorem isOpen_unitsOrdZero : IsOpen (E.unitsOrdZero : Set E.Lˣ) := by
  have hset : (E.unitsOrdZero : Set E.Lˣ) =
      ⋂ j, {u : E.Lˣ | ValuativeRel.valuation (E.B j) ((u : E.L) j) = 1} := by
    ext u
    rw [Set.mem_iInter]
    exact forall_congr' fun j => ofInstances_ord_eq_zero_iff (E.units_apply_ne_zero u j)
  rw [hset]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_setOf_valuation_eq_one.preimage ((continuous_apply j).comp Units.continuous_val)

end UnramifiedEtaleCoordinates

namespace SimilitudeChartDatum

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- Base change of multipliers is injective. -/
theorem extendScalars_injective : Function.Injective D.extendScalars := by
  intro a b h
  funext i
  apply Units.ext
  have : Nontrivial (D.relative i).extension.L := by
    obtain ⟨j⟩ := (D.relative i).extension.nonempty
    exact Pi.nontrivial_at j
  have := congrArg (fun x : D.Aₑ => ((x i : (D.relative i).extension.Lˣ) :
    (D.relative i).extension.L)) h
  exact (algebraMap (F i) (D.relative i).extension.L).injective this

/-- Base change of common base scalars is the common extension scalar. -/
theorem extendScalars_scalars₀ (t : F₀ˣ) :
    D.extendScalars (D.scalars₀ t) =
      D.scalarsₑ (Units.map (algebraMap F₀ D.extension.L).toMonoidHom t) := by
  funext i
  apply Units.ext
  change algebraMap (F i) (D.relative i).extension.L (algebraMap F₀ (F i) (t : F₀)) =
    D.tensor i (1 ⊗ₜ[F₀] algebraMap F₀ D.extension.L (t : F₀))
  rw [Algebra.algebraMap_eq_smul_one (t : F₀) (A := D.extension.L), TensorProduct.tmul_smul,
    TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one, D.tensor_left]

/-- A common extension scalar fixed by the cyclic action comes from the base field. -/
theorem exists_scalars₀_of_scalarsₑ [Nonempty I] (s : D.extension.Lˣ)
    (hs : D.scalarAction (D.scalarsₑ s) = D.scalarsₑ s) :
    ∃ t : F₀ˣ, Units.map (algebraMap F₀ D.extension.L).toMonoidHom t = s := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hfix : D.generator (s : D.extension.L) = s := by
    rw [D.scalarAction_scalarsₑ_eq] at hs
    have := congrArg (fun x : D.Aₑ => ((x i : (D.relative i).extension.Lˣ) :
      (D.relative i).extension.L)) hs
    exact D.scalarRingHomₑ_injective i this
  have hfix' : D.generator ((s⁻¹ : D.extension.Lˣ) : D.extension.L) = (s⁻¹ : D.extension.Lˣ) := by
    have h1 : D.generator (s : D.extension.L) * D.generator ((s⁻¹ : D.extension.Lˣ) :
        D.extension.L) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hfix] at h1
    calc D.generator ((s⁻¹ : D.extension.Lˣ) : D.extension.L)
        = (s⁻¹ : D.extension.Lˣ) * ((s : D.extension.L) *
          D.generator ((s⁻¹ : D.extension.Lˣ) : D.extension.L)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h1, mul_one]
  obtain ⟨u, hu⟩ := D.cyclic.2.2.2.2 _ hfix
  obtain ⟨v, hv⟩ := D.cyclic.2.2.2.2 _ hfix'
  have : Nontrivial D.extension.L := by
    obtain ⟨j⟩ := D.extension.nonempty
    exact Pi.nontrivial_at j
  have huv : u * v = 1 := (algebraMap F₀ D.extension.L).injective (by
    rw [map_mul, hu, hv, map_one, Units.mul_inv])
  exact ⟨⟨u, v, huv, by rw [mul_comm, huv]⟩, Units.ext hu⟩

/-- A base multiplier satisfies the chart constraint exactly when its base change does. -/
theorem extendScalars_mem_Cₑ_iff [Nonempty I] (c : ChartMultiplierConstraint) (a : D.A₀) :
    D.extendScalars a ∈ D.Cₑ c ↔ a ∈ D.C₀ c := by
  cases c with
  | common =>
    change D.extendScalars a ∈ D.scalarsₑ.range ↔ a ∈ D.scalars₀.range
    constructor
    · rintro ⟨s, hs⟩
      have hfix : D.scalarAction (D.scalarsₑ s) = D.scalarsₑ s := by
        rw [hs]
        funext i
        apply Units.ext
        exact (D.relative i).generator.commutes ((a i : F i))
      obtain ⟨t, rfl⟩ := D.exists_scalars₀_of_scalarsₑ s hfix
      refine ⟨t, D.extendScalars_injective ?_⟩
      rw [D.extendScalars_scalars₀, hs]
    · rintro ⟨t, rfl⟩
      exact ⟨_, (D.extendScalars_scalars₀ t).symm⟩
  | one =>
    change D.extendScalars a ∈ (⊥ : Subgroup D.Aₑ) ↔ a ∈ (⊥ : Subgroup D.A₀)
    rw [Subgroup.mem_bot, Subgroup.mem_bot, ← map_one D.extendScalars]
    exact D.extendScalars_injective.eq_iff

/-- A common extension multiplier whose image in one factor has order zero has order zero. -/
theorem mem_unitsOrdZero_of_scalarsₑ (s : D.extension.Lˣ) (i : I)
    (hs : D.scalarsₑ s i ∈ (D.relative i).extension.unitsOrdZero) :
    s ∈ D.extension.unitsOrdZero := by
  have hle (x : D.extension.Lˣ) (hx : D.scalarsₑ x i ∈ (D.relative i).extension.unitsOrdZero)
      (j : D.extension.I) :
      ValuativeRel.valuation (D.extension.B j) ((x : D.extension.L) j) ≤ 1 := by
    refine LocalFieldRingHom.valuation_le_one_of_injective_pi (D.scalarRingHomₑ i)
      (D.scalarRingHomₑ_injective i) (fun k => ?_) j
    have hne : D.scalarRingHomₑ i x k ≠ 0 := pi_units_apply_ne_zero (D.scalarsₑ x i) k
    exact ((ofInstances_ord_eq_zero_iff hne).mp (hx k)).le
  intro j
  have h1 := hle s hs j
  have h2 := hle s⁻¹ (by rw [map_inv]; exact inv_mem hs) j
  refine (ofInstances_ord_eq_zero_iff (D.extension.units_apply_ne_zero s j)).mpr ?_
  refine valuation_eq_one_of_mul_eq_one ?_ h1 h2
  rw [← Pi.mul_apply, ← Units.val_mul, mul_inv_cancel, Units.val_one, Pi.one_apply]

variable [NeZero n]

/-- The ordinary centralizer in the product is the product of the relative centralizers. -/
def centralizerPiEquiv₀ (γ : D.P₀) :
    twistedCentralizer (MonoidHom.id D.P₀) γ ≃ₜ*
      ∀ i, (D.relative i).base.centralizer (γ i) :=
  piSubgroupEquiv (fun i => (D.relative i).base.centralizer (γ i)) _ fun x => by
    rw [mem_twistedCentralizer]
    simp only [Subgroup.mem_centralizer_singleton_iff, MonoidHom.id_apply]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, funext_iff]
    simp only [Pi.mul_apply]
    exact forall_congr' fun i => eq_comm

/-- The twisted centralizer in the product is the product of the relative ones. -/
def centralizerPiEquivₑ (δ : D.Pₑ) :
    twistedCentralizer D.action.toMonoidHom δ ≃ₜ*
      ∀ i, (D.relative i).normTwistedCentralizer (δ i) :=
  piSubgroupEquiv (fun i => (D.relative i).normTwistedCentralizer (δ i)) _ fun x => by
    rw [mem_twistedCentralizer, funext_iff]
    rfl

/-- The relative transport of a regular centralizer at an associated pair. -/
def relativeCentralizerConj {γ : D.P₀} {δ : D.Pₑ} (hγ : D.IsRegular γ)
    (hδ : δ ∈ D.ambientNormFibre γ) (i : I) :
    (D.relative i).base.centralizer (γ i) ≃ₜ* (D.relative i).normTwistedCentralizer (δ i) :=
  (D.relative i).twistedCentralizerConj (hγ i) (hδ i).2.choose (hδ i).2.choose_spec (hδ i).1

/-- The product of the relative transports of regular centralizers at an associated pair. -/
def associatedCentralizerEquiv {γ : D.P₀} {δ : D.Pₑ} (hγ : D.IsRegular γ)
    (hδ : δ ∈ D.ambientNormFibre γ) :
    twistedCentralizer (MonoidHom.id D.P₀) γ ≃ₜ* twistedCentralizer D.action.toMonoidHom δ :=
  (D.centralizerPiEquiv₀ γ).trans ((piContinuousMulEquiv (D.relativeCentralizerConj hγ hδ)).trans
    (D.centralizerPiEquivₑ δ).symm)

/-- The transport of associated centralizers preserves multipliers. -/
theorem νₑ_associatedCentralizerEquiv {γ : D.P₀} {δ : D.Pₑ} (hγ : D.IsRegular γ)
    (hδ : δ ∈ D.ambientNormFibre γ) (t : twistedCentralizer (MonoidHom.id D.P₀) γ) :
    D.νₑ (D.associatedCentralizerEquiv hγ hδ t).val = D.extendScalars (D.ν₀ t.val) := by
  funext i
  rfl

/-- Base change carries the multipliers of the ordinary centralizer onto those of the
associated twisted centralizer. -/
theorem map_extendScalars_map_ν₀ {γ : D.P₀} {δ : D.Pₑ} (hγ : D.IsRegular γ)
    (hδ : δ ∈ D.ambientNormFibre γ) :
    ((twistedCentralizer (MonoidHom.id D.P₀) γ).map D.ν₀).map D.extendScalars =
      (twistedCentralizer D.action.toMonoidHom δ).map D.νₑ := by
  let e := D.associatedCentralizerEquiv hγ hδ
  ext b
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨a, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨(e ⟨t, ht⟩).val, (e ⟨t, ht⟩).property,
      D.νₑ_associatedCentralizerEquiv hγ hδ ⟨t, ht⟩⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := e.surjective ⟨y, hy⟩
    refine ⟨D.ν₀ t.val, ⟨t.val, t.property, rfl⟩, ?_⟩
    rw [← D.νₑ_associatedCentralizerEquiv hγ hδ t]
    exact congrArg (fun z : twistedCentralizer D.action.toMonoidHom δ => D.νₑ z.val) ht

/-- The same base change matches the chart parts of the two multiplier images. -/
theorem map_extendScalars_map_ν₀_inf [Nonempty I] (c : ChartMultiplierConstraint)
    {γ : D.P₀} {δ : D.Pₑ} (hγ : D.IsRegular γ) (hδ : δ ∈ D.ambientNormFibre γ) :
    (((twistedCentralizer (MonoidHom.id D.P₀) γ).map D.ν₀) ⊓ D.Q₀ c).map D.extendScalars =
      ((twistedCentralizer D.action.toMonoidHom δ).map D.νₑ) ⊓ D.Qₑ c := by
  have hmap := D.map_extendScalars_map_ν₀ hγ hδ
  ext b
  constructor
  · rintro ⟨a, ⟨ha, -, haC⟩, rfl⟩
    have hb : D.extendScalars a ∈ (twistedCentralizer D.action.toMonoidHom δ).map D.νₑ := by
      rw [← hmap]
      exact ⟨a, ha, rfl⟩
    refine ⟨hb, ?_, (D.extendScalars_mem_Cₑ_iff c a).mpr haC⟩
    obtain ⟨y, -, hy⟩ := hb
    exact ⟨y, hy⟩
  · rintro ⟨hb, -, hbC⟩
    rw [← hmap] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    refine ⟨a, ⟨ha, ?_, (D.extendScalars_mem_Cₑ_iff c a).mp hbC⟩, rfl⟩
    obtain ⟨t, -, rfl⟩ := ha
    exact ⟨t, rfl⟩

/-- The ordinary multipliers of the product level are the multipliers of order zero. -/
theorem mem_map_ν₀_K₀_iff (a : D.A₀) :
    a ∈ D.K₀.map D.ν₀ ↔ ∀ i, (LocalFieldData.ofInstances (F i)).ord ((a i : (F i)ˣ) : F i) = 0 := by
  constructor
  · rintro ⟨k, hk, rfl⟩ i
    exact ((D.relative i).valuation_base_scalar_eq_one_iff _).mp fun w =>
      (D.relative i).base.valuation_scalar_multiplier_of_mem_K (hk i (Set.mem_univ i)) w
  · intro h
    have hz (i : I) := (D.relative i).base.exists_central_of_valuation_eq_one (a i)
      (((D.relative i).valuation_base_scalar_eq_one_iff _).mpr (h i))
    choose z hzK _ _ hz using hz
    exact ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hzK i, funext hz⟩

/-- The ordinary multipliers of the product level form an open subgroup. -/
theorem isOpen_map_ν₀_K₀ [Finite I] :
    IsOpen ((D.K₀.map D.ν₀ : Subgroup D.A₀) : Set D.A₀) := by
  have hset : ((D.K₀.map D.ν₀ : Subgroup D.A₀) : Set D.A₀) =
      Set.univ.pi fun i => {u : (F i)ˣ | ValuativeRel.valuation (F i) (u : F i) = 1} := by
    ext a
    simp only [SetLike.mem_coe, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq]
    rw [D.mem_map_ν₀_K₀_iff]
    exact forall_congr' fun i => ofInstances_ord_eq_zero_iff (Units.ne_zero _)
  rw [hset]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    isOpen_setOf_valuation_eq_one.preimage Units.continuous_val

/-- The extension multipliers of the product level form an open subgroup. -/
theorem isOpen_map_νₑ_Kₑ [Finite I] :
    IsOpen ((D.Kₑ.map D.νₑ : Subgroup D.Aₑ) : Set D.Aₑ) := by
  have hset : ((D.Kₑ.map D.νₑ : Subgroup D.Aₑ) : Set D.Aₑ) =
      Set.univ.pi fun i => ((D.relative i).extension.unitsOrdZero : Set _) := by
    ext b
    simp only [SetLike.mem_coe, Set.mem_pi, Set.mem_univ, true_implies]
    exact D.mem_map_νₑ_Kₑ_iff b
  rw [hset]
  exact isOpen_set_pi Set.finite_univ fun i _ => (D.relative i).extension.isOpen_unitsOrdZero

/-- Base change of multipliers preserves and reflects multipliers of the product levels. -/
theorem extendScalars_mem_map_Kₑ_iff (a : D.A₀) :
    D.extendScalars a ∈ D.Kₑ.map D.νₑ ↔ a ∈ D.K₀.map D.ν₀ := by
  rw [D.mem_map_νₑ_Kₑ_iff, D.mem_map_ν₀_K₀_iff]
  refine forall_congr' fun i => ?_
  obtain ⟨j⟩ : Nonempty (D.relative i).extension.I := inferInstance
  have hk (k : (D.relative i).extension.I) :
      ((D.relative i).extension.localData k).ord
          (((D.extendScalars a i : (D.relative i).extension.Lˣ) :
            (D.relative i).extension.L) k) =
        (LocalFieldData.ofInstances (F i)).ord ((a i : (F i)ˣ) : F i) :=
    (D.relative i).extension.ord_algebraMap k _
  exact ⟨fun h => (hk j).symm.trans (h j), fun h k => (hk k).trans h⟩

/-- The unit classes of the multiplier quotients correspond under base change. -/
theorem exists_Kₑ_extendScalars_iff [Nonempty I] (c : ChartMultiplierConstraint) (a : D.A₀) :
    (∃ k ∈ D.Kₑ, (D.νₑ k)⁻¹ * D.extendScalars a ∈ D.Cₑ c) ↔
      ∃ k ∈ D.K₀, (D.ν₀ k)⁻¹ * a ∈ D.C₀ c := by
  constructor
  · rintro ⟨k, hk, hkC⟩
    cases c with
    | one =>
      change _ ∈ (⊥ : Subgroup D.Aₑ) at hkC
      rw [Subgroup.mem_bot, inv_mul_eq_one] at hkC
      obtain ⟨k₀, hk₀, hk₀a⟩ := (D.extendScalars_mem_map_Kₑ_iff a).mp ⟨k, hk, hkC⟩
      refine ⟨k₀, hk₀, ?_⟩
      rw [hk₀a, inv_mul_cancel]
      exact one_mem _
    | common =>
      obtain ⟨s, hs⟩ := hkC
      have hfix : D.scalarAction (D.extendScalars a) = D.extendScalars a := by
        funext i
        apply Units.ext
        exact (D.relative i).generator.commutes ((a i : F i))
      have hcob : Units.map D.generator.toMonoidHom s / s ∈ D.extension.unitsOrdZero := by
        obtain ⟨i⟩ := ‹Nonempty I›
        refine D.mem_unitsOrdZero_of_scalarsₑ _ i ?_
        have hw : D.scalarsₑ (Units.map D.generator.toMonoidHom s / s) =
            D.scalarAction (D.νₑ k)⁻¹ / (D.νₑ k)⁻¹ := by
          rw [map_div]
          change D.scalarsₑ (Units.map D.generator.toRingHom.toMonoidHom s) / D.scalarsₑ s = _
          rw [← D.scalarAction_scalarsₑ_eq, hs, map_mul, hfix]
          exact mul_div_mul_right_eq_div _ _ _
        rw [hw]
        have hk' : (D.νₑ k)⁻¹ i ∈ (D.relative i).extension.unitsOrdZero :=
          (D.mem_map_νₑ_Kₑ_iff _).mp (inv_mem ⟨k, hk, rfl⟩) i
        exact (D.relative i).extension.unitsOrdZero.div_mem
          ((D.relative i).extension.hasConstantOrd_zero_algEquiv (D.relative i).generator _ hk')
          hk'
      obtain ⟨t, ht⟩ := D.extension.exists_div_algebraMap_mem_unitsOrdZero D.cyclic s hcob
      have hsu : D.scalarsₑ s = D.extendScalars (D.scalars₀ t) *
          D.scalarsₑ (s / Units.map (algebraMap F₀ D.extension.L).toMonoidHom t) := by
        rw [D.extendScalars_scalars₀, ← map_mul, mul_div_cancel]
      have hmem : D.extendScalars ((D.scalars₀ t)⁻¹ * a) ∈ D.Kₑ.map D.νₑ := by
        rw [D.mem_map_νₑ_Kₑ_iff]
        intro i
        have hkm := (D.mem_map_νₑ_Kₑ_iff _).mp ⟨k, hk, rfl⟩ i
        have hu := D.scalarsₑ_mem_unitsOrdZero _ ht i
        have heq : D.extendScalars ((D.scalars₀ t)⁻¹ * a) =
            D.νₑ k * D.scalarsₑ (s / Units.map (algebraMap F₀ D.extension.L).toMonoidHom t) := by
          rw [map_mul, map_inv, ← mul_inv_cancel_left (D.νₑ k) (D.extendScalars a), ← hs, hsu,
            mul_left_comm (D.extendScalars (D.scalars₀ t))⁻¹ (D.νₑ k), inv_mul_cancel_left]
        rw [heq]
        exact (D.relative i).extension.unitsOrdZero.mul_mem hkm hu
      obtain ⟨k₀, hk₀, hk₀a⟩ := (D.extendScalars_mem_map_Kₑ_iff _).mp hmem
      refine ⟨k₀, hk₀, ?_⟩
      rw [hk₀a]
      refine ⟨t, ?_⟩
      change D.scalars₀ t = ((D.scalars₀ t)⁻¹ * a)⁻¹ * a
      rw [mul_inv_rev, inv_inv, mul_comm a⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  · rintro ⟨k, hk, hkC⟩
    obtain ⟨k', hk', hk'a⟩ := (D.extendScalars_mem_map_Kₑ_iff (D.ν₀ k)).mpr ⟨k, hk, rfl⟩
    refine ⟨k', hk', ?_⟩
    rw [hk'a, ← map_inv, ← map_mul]
    exact (D.extendScalars_mem_Cₑ_iff c _).mpr hkC

/-- The extension chart group is closed in the extension product. -/
theorem isClosed_Jₑ [Finite I] [Nonempty I] (c : ChartMultiplierConstraint) :
    IsClosed (D.Jₑ c : Set D.Pₑ) := by
  classical
  let m : D.Pₑ → ∀ i, (D.relative i).extension.L := fun g i =>
    ((D.νₑ g i : (D.relative i).extension.Lˣ) : (D.relative i).extension.L)
  have hm : Continuous m := continuous_pi fun i =>
    Units.continuous_val.comp ((D.relative i).upper.continuous_multiplier.comp (continuous_apply i))
  cases c with
  | one =>
    have hset : (D.Jₑ .one : Set D.Pₑ) = m ⁻¹' {1} := by
      ext g
      change D.νₑ g ∈ (⊥ : Subgroup D.Aₑ) ↔ m g = 1
      rw [Subgroup.mem_bot]
      constructor
      · intro h
        funext i
        change ((D.νₑ g i : (D.relative i).extension.Lˣ) : (D.relative i).extension.L) = 1
        rw [h]
        rfl
      · intro h
        funext i
        exact Units.ext (congrFun h i)
    rw [hset]
    exact isClosed_singleton.preimage hm
  | common =>
    refine isClosed_of_isClosed_inf_of_isOpen D.isOpen_Kₑ ?_
    let i₀ : I := Classical.arbitrary I
    let φ : D.extension.L → ∀ i, (D.relative i).extension.L := fun a i => D.scalarRingHomₑ i a
    have hφ : Continuous φ := continuous_pi fun i => D.continuous_scalarRingHomₑ i
    let B₁ : Set D.extension.L :=
      Set.univ.pi fun j => {x | ValuativeRel.valuation (D.extension.B j) x ≤ 1}
    have hB : IsCompact B₁ := isCompact_univ_pi fun j =>
      IsNonarchimedeanLocalField.isCompact_closedBall (D.extension.B j) 1
    have hset : ((D.Jₑ .common ⊓ D.Kₑ : Subgroup D.Pₑ) : Set D.Pₑ) =
        (D.Kₑ : Set D.Pₑ) ∩ m ⁻¹' (φ '' B₁) := by
      ext g
      simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_preimage]
      rw [and_comm]
      refine and_congr_right fun hU => ?_
      change D.νₑ g ∈ D.scalarsₑ.range ↔ _
      constructor
      · rintro ⟨s, hs⟩
        have hv (k : (D.relative i₀).extension.I) :
            ValuativeRel.valuation _ (D.scalarRingHomₑ i₀ s k) ≤ 1 := by
          have hord : D.νₑ g i₀ ∈ (D.relative i₀).extension.unitsOrdZero :=
            (D.mem_map_νₑ_Kₑ_iff _).mp ⟨g, hU, rfl⟩ i₀
          rw [← hs] at hord
          have hne : D.scalarRingHomₑ i₀ s k ≠ 0 := pi_units_apply_ne_zero (D.scalarsₑ s i₀) k
          exact ((ofInstances_ord_eq_zero_iff hne).mp (hord k)).le
        refine ⟨s, fun j _ => LocalFieldRingHom.valuation_le_one_of_injective_pi
          (D.scalarRingHomₑ i₀) (D.scalarRingHomₑ_injective i₀) hv j, ?_⟩
        funext i
        change D.scalarRingHomₑ i s = ((D.νₑ g i : (D.relative i).extension.Lˣ) :
          (D.relative i).extension.L)
        rw [← hs]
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
          have h2 : D.scalarRingHomₑ i₀ a = m g i₀ := congrFun ha i₀
          rw [h2, Units.mul_right_eq_zero] at h1
          have h4 : (Pi.single j 1 : D.extension.L) = 0 :=
            D.scalarRingHomₑ_injective i₀ (h1.trans (map_zero _).symm)
          have h5 := congrFun h4 j
          simp at h5
        have hu : IsUnit a := Pi.isUnit_iff.mpr fun j => (ha0 j).isUnit
        refine ⟨hu.unit, ?_⟩
        funext i
        apply Units.ext
        exact congrFun ha i
    rw [hset]
    exact (Subgroup.isClosed_of_isOpen _ D.isOpen_Kₑ).inter
      ((hB.image hφ).isClosed.preimage hm)

section Measures

open MeasureTheory Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 2200000 in
/-- At an associated regular pair, the transport of centralizers matches the multiplier
images and carries the chart centralizer Haar measure of any chart orbital disintegration
to that of any other, as soon as it carries the ambient centralizer measures. -/
theorem chartAssociatedCentralizerMeasures [Finite I] [Nonempty I] (c : ChartMultiplierConstraint)
    (γ : D.J₀ c) (δ : D.Jₑ c) (hγ : D.IsRegular γ.val) (hδ : δ.val ∈ D.ambientNormFibre γ.val) :
    ChartAssociatedCentralizerMeasures D c γ δ := by
  let : MeasurableSpace D.P₀ := borel D.P₀
  have : BorelSpace D.P₀ := ⟨rfl⟩
  let : MeasurableSpace D.Pₑ := borel D.Pₑ
  have : BorelSpace D.Pₑ := ⟨rfl⟩
  let e := D.associatedCentralizerEquiv hγ hδ
  refine ⟨D.map_extendScalars_map_ν₀ hγ hδ, D.map_extendScalars_map_ν₀_inf c hγ hδ, e,
    D.νₑ_associatedCentralizerEquiv hγ hδ, ?_⟩
  intro μP₀ μPₑ μT₀ μTₑ M₀ Mₑ he
  have heH : ∀ x : twistedCentralizer (MonoidHom.id D.P₀) γ.val,
      e x ∈ ((D.Cₑ c).comap D.νₑ).subgroupOf (twistedCentralizer D.action.toMonoidHom δ.val) ↔
        x ∈ ((D.C₀ c).comap D.ν₀).subgroupOf (twistedCentralizer (MonoidHom.id D.P₀) γ.val) := by
    intro x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    change D.νₑ (e x).val ∈ D.Cₑ c ↔ D.ν₀ x.val ∈ D.C₀ c
    rw [D.νₑ_associatedCentralizerEquiv]
    exact D.extendScalars_mem_Cₑ_iff c _
  refine ⟨subgroupContinuousMulEquiv e _ _ heH, fun t => rfl, ?_⟩
  have hT₀ : IsClosed (twistedCentralizer (MonoidHom.id D.P₀) γ.val : Set D.P₀) :=
    isClosed_twistedCentralizer _ continuous_id _
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id D.P₀) γ.val) :=
    hT₀.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace (twistedCentralizer D.action.toMonoidHom δ.val) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have (i : I) : SecondCountableTopology (D.relative i).upper.G :=
    (D.relative i).upper.secondCountableTopology_G
  have : SecondCountableTopology D.Pₑ := inferInstance
  have : SecondCountableTopology (twistedCentralizer D.action.toMonoidHom δ.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hH' : IsClosed ((((D.Cₑ c).comap D.νₑ).subgroupOf
      (twistedCentralizer D.action.toMonoidHom δ.val) : Subgroup _) :
      Set (twistedCentralizer D.action.toMonoidHom δ.val)) :=
    (D.isClosed_Jₑ c).preimage continuous_subtype_val
  have := M₀.intersectionHaar_isHaar
  have := M₀.intersectionHaar_right
  have := Mₑ.intersectionHaar_isHaar
  have := Mₑ.intersectionHaar_right
  obtain ⟨-, hW₀⟩ := M₀.chartUnitSet_spec D.isOpen_map_ν₀_K₀
  obtain ⟨hWₑm, hWₑ⟩ := Mₑ.chartUnitSet_spec D.isOpen_map_νₑ_Kₑ
  refine measurePreserving_subgroupContinuousMulEquiv_of_isCompatible e he hH' heH
    M₀.intersection_compatible Mₑ.intersection_compatible hWₑm ?_ hW₀ hWₑ
  ext q
  induction q using Quotient.inductionOn with
  | h t =>
    change leftQuotientMap _ (e t) ∈ chartUnitSet _ _ _ _ ↔
      leftQuotientMap _ t ∈ chartUnitSet _ _ _ _
    rw [leftQuotientMap_mem_chartUnitSet_iff, leftQuotientMap_mem_chartUnitSet_iff,
      chartMultiplierProjection_mem_map_iff, chartMultiplierProjection_mem_map_iff,
      D.νₑ_associatedCentralizerEquiv]
    exact D.exists_Kₑ_extendScalars_iff c _

end Measures

end SimilitudeChartDatum

end Langlands.BaseChange.Unitary
