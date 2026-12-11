import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Haar
import Langlands.BaseChange.Unitary.SimilitudeChartOrd
import Langlands.BaseChange.Unitary.SimilitudeChartProductSatake

/-! # Satake coefficients of spherical extensions on the chart products

See `SimilitudeChartCoefficients.md`.
-/

noncomputable section

set_option autoImplicit false

open Topology MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

section SphericalExtensions

variable {P : Type*} [Group P] [TopologicalSpace P] {J K : Subgroup P} {f : SchwartzBruhat J}
  {F : SchwartzBruhat P}

namespace IsChartSphericalExtension

/-- A spherical extension agrees with the chart function on the chart. -/
theorem apply_of_mem (hF : IsChartSphericalExtension J K f F) {x : P} (hx : x ∈ J) :
    F x = f ⟨x, hx⟩ :=
  hF.on_doubleCosets ⟨x, hx⟩ x (DoubleCoset.mem_doubleCoset_self _ _ _)

theorem apply_eq_chartTestOnProduct (hF : IsChartSphericalExtension J K f F) {x : P}
    (hx : x ∈ J) : F x = chartTestOnProduct J f x := by
  rw [hF.apply_of_mem hx]
  unfold chartTestOnProduct
  simp only [hx, ↓reduceDIte]

/-- A chart function with a spherical extension is bi-invariant under the chart level. -/
theorem chart_mem_biInvariant (hF : IsChartSphericalExtension J K f F) :
    f ∈ Hecke.TestFunction.biInvariant (K.subgroupOf J) (K.subgroupOf J) :=
  ⟨fun k x => (hF.apply_of_mem (k * x).property).symm.trans
      ((hF.spherical.1 ⟨k.val.val, k.property⟩ x.val).trans (hF.apply_of_mem x.property)),
    fun k x => (hF.apply_of_mem (x * k).property).symm.trans
      ((hF.spherical.2 ⟨k.val.val, k.property⟩ x.val).trans (hF.apply_of_mem x.property))⟩

theorem exists_mem_doubleCoset (hF : IsChartSphericalExtension J K f F) {y : P}
    (hy : F y ≠ 0) : ∃ x : J, y ∈ DoubleCoset.doubleCoset x.val (K : Set P) K :=
  Set.mem_iUnion.mp (hF.support hy)

end IsChartSphericalExtension

end SphericalExtensions

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- Conjugation by a diagonal point of the hyperspecial level preserves the radical level. -/
theorem torusConj_preimage_radicalLevel {k : C.T} (hk : k.val ∈ C.K.subgroup) :
    C.torusConj k ⁻¹' (C.radicalLevel.subgroup : Set C.N) = C.radicalLevel.subgroup := by
  ext u
  change k.val * u.val * k.val⁻¹ ∈ C.K.subgroup ↔ u.val ∈ C.K.subgroup
  constructor
  · intro h
    have h' := C.K.subgroup.mul_mem (C.K.subgroup.mul_mem (C.K.subgroup.inv_mem hk) h) hk
    have e : k.val⁻¹ * (k.val * u.val * k.val⁻¹) * k.val = u.val := by group
    rwa [e] at h'
  · intro h
    exact C.K.subgroup.mul_mem (C.K.subgroup.mul_mem hk h) (C.K.subgroup.inv_mem hk)

omit [T2Space S] [NeZero n] in
theorem torusConj_mul (t k : C.T) :
    C.torusConj (t * k) = (C.torusConj k).trans (C.torusConj t) := by
  refine ContinuousMulEquiv.ext fun u => Subtype.ext ?_
  change (t * k).val * u.val * (t * k).val⁻¹ = t.val * (k.val * u.val * k.val⁻¹) * t.val⁻¹
  rw [Subgroup.coe_mul]
  group

/-- Conjugation by a diagonal point of the hyperspecial level has modulus one. -/
theorem borelModulus_eq_one_of_mem_K {k : C.T} (hk : k.val ∈ C.K.subgroup) :
    C.borelModulus k = 1 := by
  let := C.locallyCompactSpace_N
  have : C.radicalHaar.IsHaarMeasure := by unfold SimilitudeModel.radicalHaar; infer_instance
  have : C.radicalHaar.Regular := by unfold SimilitudeModel.radicalHaar; infer_instance
  have h := mulEquivHaarChar_smul_preimage C.radicalHaar (C.torusConj k)
    (X := (C.radicalLevel.subgroup : Set C.N))
  rw [C.torusConj_preimage_radicalLevel hk, radicalHaar_level] at h
  have h' : (mulEquivHaarChar (C.torusConj k) : ENNReal) = 1 := by simpa using h
  exact ENNReal.coe_eq_one.mp h'

/-- Conjugation by a diagonal point of the hyperspecial level preserves the radical Haar
measure. -/
theorem map_torusConj_radicalHaar {k : C.T} (hk : k.val ∈ C.K.subgroup) :
    C.radicalHaar.map (C.torusConj k) = C.radicalHaar := by
  let := C.locallyCompactSpace_N
  have : C.radicalHaar.IsHaarMeasure := by unfold SimilitudeModel.radicalHaar; infer_instance
  have : C.radicalHaar.Regular := by unfold SimilitudeModel.radicalHaar; infer_instance
  have h := mulEquivHaarChar_smul_map C.radicalHaar (C.torusConj k)
  have h1 : mulEquivHaarChar (C.torusConj k) = 1 := C.borelModulus_eq_one_of_mem_K hk
  rwa [h1, one_smul] at h

theorem measurePreserving_torusConj {k : C.T} (hk : k.val ∈ C.K.subgroup) :
    MeasurePreserving (C.torusConj k) C.radicalHaar C.radicalHaar :=
  ⟨(C.torusConj k).continuous.measurable, C.map_torusConj_radicalHaar hk⟩

theorem borelModulus_mul_of_mem_K (t : C.T) {k : C.T} (hk : k.val ∈ C.K.subgroup) :
    C.borelModulus (t * k) = C.borelModulus t := by
  let := C.locallyCompactSpace_N
  have h1 : mulEquivHaarChar (C.torusConj k) = 1 := C.borelModulus_eq_one_of_mem_K hk
  change mulEquivHaarChar (C.torusConj (t * k)) = mulEquivHaarChar (C.torusConj t)
  rw [torusConj_mul, mulEquivHaarChar_trans, h1, one_mul]

end SimilitudeModel

section Chart

set_option synthInstance.maxHeartbeats 150000

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem multiplierOrd₀_mul (a b : D.A₀) :
    D.multiplierOrd₀ (a * b) = D.multiplierOrd₀ a + D.multiplierOrd₀ b := by
  funext i
  exact LocalFieldData.ord_mul _ (a i).ne_zero (b i).ne_zero

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem multiplierOrdₑ_mul (a b : D.Aₑ) :
    D.multiplierOrdₑ (a * b) = D.multiplierOrdₑ a + D.multiplierOrdₑ b := by
  funext i j
  exact (D.relative i).extension.ord_units_mul_apply (a i) (b i) j

omit [Fintype I] [Nonempty I] [NeZero n] in
/-- The orders of the ordinary multipliers, as a homomorphism to the multiplicative group of
integer vectors indexed by the places. -/
def multiplierOrdHom₀ : D.A₀ →* Multiplicative (I → ℤ) :=
  MonoidHom.mk' (fun s => Multiplicative.ofAdd (D.multiplierOrd₀ s)) fun a b => by
    rw [D.multiplierOrd₀_mul, ofAdd_add]

omit [Fintype I] [Nonempty I] [NeZero n] in
@[simp] theorem multiplierOrdHom₀_apply (s : D.A₀) :
    D.multiplierOrdHom₀ s = Multiplicative.ofAdd (D.multiplierOrd₀ s) := rfl

omit [Fintype I] [Nonempty I] in
/-- Multipliers of points of the ordinary product level have order zero. -/
theorem multiplierOrd₀_ν₀_of_mem_K {k : D.P₀} (hk : k ∈ D.K₀) :
    D.multiplierOrd₀ (D.ν₀ k) = 0 := by
  funext i
  exact ((D.relative i).valuation_base_scalar_eq_one_iff _).mp
    ((D.relative i).base.valuation_scalar_multiplier_of_mem_K (hk i (Set.mem_univ i)))

omit [Fintype I] [Nonempty I] in
/-- Multipliers of points of the extension product level have order zero. -/
theorem multiplierOrdₑ_νₑ_of_mem_K {k : D.Pₑ} (hk : k ∈ D.Kₑ) :
    D.multiplierOrdₑ (D.νₑ k) = 0 := by
  funext i j
  exact ((D.relative i).valuation_upper_scalar_eq_one_iff _).mp
    ((D.relative i).upper.valuation_scalar_multiplier_of_mem_K (hk i (Set.mem_univ i))) j

omit [Fintype I] [Nonempty I] in
theorem multiplierOrd₀_ν₀_of_mem_doubleCoset {x y : D.P₀}
    (h : y ∈ DoubleCoset.doubleCoset x (D.K₀ : Set D.P₀) D.K₀) :
    D.multiplierOrd₀ (D.ν₀ y) = D.multiplierOrd₀ (D.ν₀ x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
  rw [map_mul, map_mul, multiplierOrd₀_mul, multiplierOrd₀_mul, D.multiplierOrd₀_ν₀_of_mem_K ha,
    D.multiplierOrd₀_ν₀_of_mem_K hb, zero_add, add_zero]

omit [Fintype I] [Nonempty I] in
theorem multiplierOrdₑ_νₑ_of_mem_doubleCoset {x y : D.Pₑ}
    (h : y ∈ DoubleCoset.doubleCoset x (D.Kₑ : Set D.Pₑ) D.Kₑ) :
    D.multiplierOrdₑ (D.νₑ y) = D.multiplierOrdₑ (D.νₑ x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := DoubleCoset.mem_doubleCoset.mp h
  rw [map_mul, map_mul, multiplierOrdₑ_mul, multiplierOrdₑ_mul, D.multiplierOrdₑ_νₑ_of_mem_K ha,
    D.multiplierOrdₑ_νₑ_of_mem_K hb, zero_add, add_zero]

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

omit [Nonempty I] in
/-- On the ordinary chart lattice the Satake coefficient of a spherical extension is that of
the chart function extended by zero. -/
theorem satakeCoefficient₀_eq_chart (c : ChartMultiplierConstraint) {f : SchwartzBruhat (D.J₀ c)}
    {F : SchwartzBruhat D.P₀} (hF : IsChartSphericalExtension (D.J₀ c) D.K₀ f F) (t : D.T₀)
    (ht : D.torusι₀ t ∈ D.J₀ c) :
    D.satakeCoefficient₀ F t = D.satakeCoefficient₀ (chartTestOnProduct (D.J₀ c) f) t := by
  have h (u : D.N₀) : F (D.torusι₀ t * D.radicalι₀ u) =
      chartTestOnProduct (D.J₀ c) f (D.torusι₀ t * D.radicalι₀ u) := by
    have hu : D.radicalι₀ u ∈ D.J₀ c := by
      change D.ν₀ (D.radicalι₀ u) ∈ D.C₀ c
      rw [D.ν₀_radicalι₀]
      exact (D.C₀ c).one_mem
    exact hF.apply_eq_chartTestOnProduct ((D.J₀ c).mul_mem ht hu)
  simp only [satakeCoefficient₀, h]

omit [Nonempty I] in
/-- On the extension chart lattice the Satake coefficient of a spherical extension is that of
the chart function extended by zero. -/
theorem satakeCoefficientₑ_eq_chart (c : ChartMultiplierConstraint) {φ : SchwartzBruhat (D.Jₑ c)}
    {Φ : SchwartzBruhat D.Pₑ} (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ) (t : D.Tₑ)
    (ht : D.torusιₑ t ∈ D.Jₑ c) :
    D.satakeCoefficientₑ Φ t = D.satakeCoefficientₑ (chartTestOnProduct (D.Jₑ c) φ) t := by
  have h (u : D.Nₑ) : Φ (D.torusιₑ t * D.radicalιₑ u) =
      chartTestOnProduct (D.Jₑ c) φ (D.torusιₑ t * D.radicalιₑ u) := by
    have hu : D.radicalιₑ u ∈ D.Jₑ c := by
      change D.νₑ (D.radicalιₑ u) ∈ D.Cₑ c
      rw [D.νₑ_radicalιₑ]
      exact (D.Cₑ c).one_mem
    exact hΦ.apply_eq_chartTestOnProduct ((D.Jₑ c).mul_mem ht hu)
  simp only [satakeCoefficientₑ, h]

omit [Nonempty I] in
/-- The ordinary Satake coefficient of a spherical extension vanishes at torus points whose
multiplier orders lie outside those of the chart. -/
theorem satakeCoefficient₀_eq_zero (c : ChartMultiplierConstraint) {f : SchwartzBruhat (D.J₀ c)}
    {F : SchwartzBruhat D.P₀} (hF : IsChartSphericalExtension (D.J₀ c) D.K₀ f F) (t : D.T₀)
    (ht : D.multiplierOrd₀ (D.ν₀ (D.torusι₀ t)) ∉ D.multiplierOrd₀ '' (D.C₀ c : Set D.A₀)) :
    D.satakeCoefficient₀ F t = 0 := by
  have h0 (u : D.N₀) : F (D.torusι₀ t * D.radicalι₀ u) = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := hF.exists_mem_doubleCoset hne
    apply ht
    refine ⟨D.ν₀ x.val, x.property, ?_⟩
    rw [← D.multiplierOrd₀_ν₀_of_mem_doubleCoset hx, map_mul, D.ν₀_radicalι₀, mul_one]
  simp only [satakeCoefficient₀, h0, integral_zero, zero_mul]

omit [Nonempty I] in
/-- The extension Satake coefficient of a spherical extension vanishes at torus points whose
multiplier orders lie outside those of the chart. -/
theorem satakeCoefficientₑ_eq_zero (c : ChartMultiplierConstraint) {φ : SchwartzBruhat (D.Jₑ c)}
    {Φ : SchwartzBruhat D.Pₑ} (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ) (t : D.Tₑ)
    (ht : D.multiplierOrdₑ (D.νₑ (D.torusιₑ t)) ∉ D.multiplierOrdₑ '' (D.Cₑ c : Set D.Aₑ)) :
    D.satakeCoefficientₑ Φ t = 0 := by
  have h0 (u : D.Nₑ) : Φ (D.torusιₑ t * D.radicalιₑ u) = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := hΦ.exists_mem_doubleCoset hne
    apply ht
    refine ⟨D.νₑ x.val, x.property, ?_⟩
    rw [← D.multiplierOrdₑ_νₑ_of_mem_doubleCoset hx, map_mul, D.νₑ_radicalιₑ, mul_one]
  simp only [satakeCoefficientₑ, h0, integral_zero, zero_mul]

omit [Nonempty I] in
/-- The ordinary Satake coefficient of a bi-`K₀`-invariant function is invariant under the
diagonal points of the level. -/
theorem satakeCoefficient₀_mul_of_mem_K {F : SchwartzBruhat D.P₀}
    (hF : F ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀) (t k : D.T₀) (hk : D.torusι₀ k ∈ D.K₀) :
    D.satakeCoefficient₀ F (t * k) = D.satakeCoefficient₀ F t := by
  have hki (i : I) : (k i).val ∈ (D.relative i).base.K.subgroup := hk i (Set.mem_univ i)
  have : ∀ i, SigmaFinite (D.relative i).base.radicalHaar :=
    fun i => (D.relative i).base.sigmaFinite_radicalHaar
  let e : D.N₀ ≃ᵐ D.N₀ := MeasurableEquiv.piCongrRight fun i =>
    ((D.relative i).base.torusConj (k i)).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (Measure.pi fun i => (D.relative i).base.radicalHaar)
      (Measure.pi fun i => (D.relative i).base.radicalHaar) :=
    measurePreserving_pi _ _ fun i => (D.relative i).base.measurePreserving_torusConj (hki i)
  have hpt (u : D.N₀) : F (D.torusι₀ (t * k) * D.radicalι₀ u) =
      F (D.torusι₀ t * D.radicalι₀ (e u)) := by
    have he : D.torusι₀ (t * k) * D.radicalι₀ u =
        D.torusι₀ t * D.radicalι₀ (e u) * D.torusι₀ k := by
      funext i
      change ((t i * k i : (D.relative i).base.T) : (D.relative i).base.G) * (u i).val =
        (t i).val * ((k i).val * (u i).val * (k i).val⁻¹) * (k i).val
      rw [Subgroup.coe_mul]
      group
    rw [he]
    exact hF.2 ⟨D.torusι₀ k, hk⟩ _
  unfold satakeCoefficient₀
  congr 1
  · simp only [hpt]
    exact hmp.integral_comp e.measurableEmbedding
      (fun u => F (D.torusι₀ t * D.radicalι₀ u))
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, SimilitudeModel.borelModulus_mul_of_mem_K _ _ (hki i)]

omit [Nonempty I] in
/-- The extension Satake coefficient of a bi-`Kₑ`-invariant function is invariant under the
diagonal points of the level. -/
theorem satakeCoefficientₑ_mul_of_mem_K {Φ : SchwartzBruhat D.Pₑ}
    (hΦ : Φ ∈ Hecke.TestFunction.biInvariant D.Kₑ D.Kₑ) (t k : D.Tₑ) (hk : D.torusιₑ k ∈ D.Kₑ) :
    D.satakeCoefficientₑ Φ (t * k) = D.satakeCoefficientₑ Φ t := by
  have hki (i : I) : (k i).val ∈ (D.relative i).upper.K.subgroup := hk i (Set.mem_univ i)
  have : ∀ i, SigmaFinite (D.relative i).upper.radicalHaar :=
    fun i => (D.relative i).upper.sigmaFinite_radicalHaar
  let e : D.Nₑ ≃ᵐ D.Nₑ := MeasurableEquiv.piCongrRight fun i =>
    ((D.relative i).upper.torusConj (k i)).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (Measure.pi fun i => (D.relative i).upper.radicalHaar)
      (Measure.pi fun i => (D.relative i).upper.radicalHaar) :=
    measurePreserving_pi _ _ fun i => (D.relative i).upper.measurePreserving_torusConj (hki i)
  have hpt (u : D.Nₑ) : Φ (D.torusιₑ (t * k) * D.radicalιₑ u) =
      Φ (D.torusιₑ t * D.radicalιₑ (e u)) := by
    have he : D.torusιₑ (t * k) * D.radicalιₑ u =
        D.torusιₑ t * D.radicalιₑ (e u) * D.torusιₑ k := by
      funext i
      change ((t i * k i : (D.relative i).upper.T) : (D.relative i).upper.G) * (u i).val =
        (t i).val * ((k i).val * (u i).val * (k i).val⁻¹) * (k i).val
      rw [Subgroup.coe_mul]
      group
    rw [he]
    exact hΦ.2 ⟨D.torusιₑ k, hk⟩ _
  unfold satakeCoefficientₑ
  congr 1
  · simp only [hpt]
    exact hmp.integral_comp e.measurableEmbedding
      (fun u => Φ (D.torusιₑ t * D.radicalιₑ u))
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, SimilitudeModel.borelModulus_mul_of_mem_K _ _ (hki i)]

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
