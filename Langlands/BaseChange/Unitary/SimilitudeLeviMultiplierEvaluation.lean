import Langlands.BaseChange.Unitary.SimilitudeLeviProductExpansion
import Langlands.BaseChange.Unitary.SimilitudeLeviProductSatake
import Langlands.BaseChange.Unitary.SimilitudeSplitSatakeEvaluation

/-! # Evaluation on a multiplier coset and its rank-one spherical test -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open MeasureTheory Topology Langlands.GeneralLinear Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

open Unramified RankinSelberg TwistedVanDijk Correspondence SimilitudeModel
open LocalFactor.PadicAbelian (integerRing integerRing_eq)
open private mem_doubleCoset_map_iff from Langlands.BaseChange.Unitary.SimilitudeSplitSphericalExpansion
open private rankOneSection scalarGeneralLinear_det
  from Langlands.BaseChange.Unitary.SimilitudeSplitSatakeEvaluation

private theorem translate_integral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (J : OpenSubgroup G) (hJ : μ (J : Set G) = 1) (g : G) (f χ : G → ℂ) (z : ℂ)
    (hf : ∀ t, f (g * t) = (J : Set G).indicator (fun _ => (1 : ℂ)) t)
    (hχ : ∀ t ∈ J, χ (g * t) = z) :
    (∫ t, f t * χ t ∂μ) = z := by
  rw [← integral_mul_left_eq_self (μ := μ) (fun t => f t * χ t) g]
  calc
    _ = ∫ t, (J : Set G).indicator (fun _ => z) t ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [hf]
      by_cases ht : t ∈ J
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, one_mul, hχ t ht]
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, zero_mul]
    _ = z := by rw [integral_indicator_const z J.isOpen.measurableSet]; simp [Measure.real, hJ]

private theorem scalar_coset {G : Type*} [CommGroup G] (J : Subgroup G) (g t : G) :
    g * t ∈ DoubleCoset.doubleCoset g J J ↔ t ∈ J := by
  rw [DoubleCoset.mem_doubleCoset]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    rw [mul_comm a g, mul_assoc] at h
    exact (mul_left_cancel h) ▸ J.mul_mem ha hb
  · intro ht
    exact ⟨1, J.one_mem, t, ht, by simp⟩

section Ring

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  (O : Subring S) (ho : IsOpen (O : Set S)) (hc : IsCompact (O : Set S))

/-- The multiplier and rank-one integral levels have corresponding double cosets. -/
theorem levelDoubleCoset_scalarGeneralLinearEquiv (g x : Sˣ) :
    levelDoubleCoset (multiplierLevel O ho hc) g x =
      (DoubleCoset.doubleCoset (scalarGeneralLinearEquiv S g)
        (GeneralLinearGroup.integralSubgroup (Fin 1) O)
        (GeneralLinearGroup.integralSubgroup (Fin 1) O)).indicator (fun _ => (1 : ℂ))
        (scalarGeneralLinearEquiv S x) := by
  classical
  have hm := mem_doubleCoset_map_iff (scalarGeneralLinearEquiv S).toMulEquiv
    (fun y => (scalarGeneralLinearEquiv_mem_integralSubgroup_iff O y).symm) g x
  change (DoubleCoset.doubleCoset g O.toSubmonoid.units O.toSubmonoid.units).indicator (fun _ => (1 : ℂ)) x = _
  rw [Set.indicator_apply, Set.indicator_apply]
  exact if_congr hm rfl rfl

private local instance : MeasurableSpace Sˣ := borel _
private local instance : BorelSpace Sˣ := ⟨rfl⟩

/-- With integral units of volume one, the multiplier Satake transform of a
level double coset is the character value at its representative. -/
theorem multiplierSatakeTransform_levelDoubleCoset (g : Sˣ)
    (β : (⊤ : Subgroup Sˣ) →* ℂˣ)
    (hβ : ∀ t : (⊤ : Subgroup Sˣ), t.val ∈ O.toSubmonoid.units → β t = 1) :
    multiplierSatakeTransform O ho hc (levelDoubleCoset (multiplierLevel O ho hc) g) β =
      (β ⟨g, Subgroup.mem_top _⟩ : ℂ) := by
  classical
  let K := multiplierTorusLevel O ho hc
  refine translate_integral (Measure.haarMeasure (levelPositiveCompacts K)) K.openSubgroup
    Measure.haarMeasure_self ⟨g, Subgroup.mem_top _⟩
    (fun t => levelDoubleCoset (multiplierLevel O ho hc) g t.val) (fun t => β t) _ ?_ ?_
  · intro t
    change (DoubleCoset.doubleCoset g O.toSubmonoid.units O.toSubmonoid.units).indicator (fun _ => (1 : ℂ)) (g * t.val) = _
    rw [Set.indicator_apply, Set.indicator_apply]
    exact if_congr (scalar_coset O.toSubmonoid.units g t.val) rfl rfl
  · intro t ht
    rw [map_mul, hβ t ht, mul_one]

end Ring

attribute [local instance high] generalLinearBorel
attribute [local instance] generalLinear_borelSpace heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField LocalFieldTopology.generalLinear_secondCountableTopology

section Field

variable {p : ℕ} [Fact p.Prime] (K : PadicField p)

/-- The rank-one spherical test of a scalar double coset. -/
def scalarSphericalTest (g : K.Carrierˣ) : SphericalHeckeAlgebra K 0 :=
  sphericalDoubleCoset 0 (scalarGeneralLinearEquiv K.Carrier g)

theorem scalarSphericalTest_value (T : K.TopologicalData) (g x : K.Carrierˣ) :
    sphericalValue 0 (scalarSphericalTest K g) (scalarGeneralLinearEquiv K.Carrier x) =
      (DoubleCoset.doubleCoset g T.toLocalFieldData.Integers.toSubmonoid.units
        T.toLocalFieldData.Integers.toSubmonoid.units).indicator (fun _ => (1 : ℂ)) x := by
  classical
  rw [scalarSphericalTest, sphericalDoubleCoset_value T, Set.indicator_apply, Set.indicator_apply]
  exact if_congr (mem_doubleCoset_map_iff (scalarGeneralLinearEquiv K.Carrier).toMulEquiv
    (fun y => (scalarGeneralLinearEquiv_mem_integralSubgroup_iff T.toLocalFieldData.Integers y).symm) g x).symm rfl rfl

/-- Unramified rank-one parameters are trivial on the integral unit group. -/
theorem scalarCharacter_trivial (z : ℂˣ) (x : K.Carrierˣ)
    (hx : x ∈ K.canonicalTopologicalData.Integers.toSubmonoid.units) :
    character K z x = 1 := by
  have hu := (Submonoid.mem_units_iff _ x).mp hx
  have hv : x.val ∈ integerRing K.canonicalTopologicalData := by rw [integerRing_eq]; exact hu.1
  have hi : (x⁻¹).val ∈ integerRing K.canonicalTopologicalData := by rw [integerRing_eq]; exact hu.2
  have h₁ := (mem_integerRing_iff_nonneg_order K.canonicalTopologicalData x.ne_zero).mp hv
  have h₂ := (mem_integerRing_iff_nonneg_order K.canonicalTopologicalData (x⁻¹).ne_zero).mp hi
  rw [Units.val_inv_eq_inv_val, K.canonicalTopologicalData.ord_inv] at h₂
  have h : K.canonicalTopologicalData.ord x.val = 0 := by omega
  rw [character_apply, h, zpow_zero]

theorem scalarSphericalTest_satake (z : ℂˣ) (ω : SphericalHeckeAlgebra K 0 →ₐ[ℂ] ℂ)
    (hω : IsSatakeCharacter K 0 (Eigenvalues.ofTuple (fun _ => z)) ω) (g : K.Carrierˣ) :
    ω (scalarSphericalTest K g) = (character K z g : ℂ) := by
  classical
  let e := scalarGeneralLinearEquiv K.Carrier
  let J := K.canonicalTopologicalData.Integers.toSubmonoid.units
  have hJ (x : K.Carrierˣ) : e x ∈ (sphericalOpenSubgroup K 0).toSubgroup ↔ x ∈ J := by
    rw [sphericalOpenSubgroup_eq_integralGL]
    exact scalarGeneralLinearEquiv_mem_integralSubgroup_iff _ _
  refine (satakeCharacter_eq_integral_sphericalPrincipalSeriesSection K _ ω hω _).trans ?_
  refine translate_integral (sphericalHaar K 0) (sphericalOpenSubgroup K 0) (sphericalHaar_self K 0)
    (e g) (sphericalValue 0 (scalarSphericalTest K g)) (sphericalPrincipalSeriesSection K (fun _ => z)) _ ?_ ?_
  · intro t
    obtain ⟨x, rfl⟩ := e.surjective t
    rw [← map_mul]
    change sphericalValue 0 (scalarSphericalTest K g) (scalarGeneralLinearEquiv K.Carrier (g * x)) = _
    rw [scalarSphericalTest_value K K.canonicalTopologicalData, Set.indicator_apply, Set.indicator_apply]
    exact if_congr ((scalar_coset J g x).trans (hJ x).symm) rfl rfl
  · intro t ht
    obtain ⟨x, rfl⟩ := e.surjective t
    rw [← map_mul, rankOneSection]
    dsimp only [e]
    rw [scalarGeneralLinear_det, map_mul, scalarCharacter_trivial K z x ((hJ x).mp ht), mul_one]

end Field

end Langlands.BaseChange.Unitary
