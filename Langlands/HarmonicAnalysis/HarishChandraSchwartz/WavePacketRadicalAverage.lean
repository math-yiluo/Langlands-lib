import Langlands.Analysis.Local.SubgroupCompactOpenHaar
import Langlands.Representation.Hecke.RegularHomCompactCompletion
import Langlands.Representation.Jacquet.IwahoriContractionRemarks

/-! # A compact projection for the truncated wave packet -/

noncomputable section

open MeasureTheory

namespace Langlands.HarishChandraSchwartz

open Langlands.Hecke Langlands.Jacquet

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ G V) (hπ : IsSmooth π)
  {U M Ubar : Subgroup G} [T2Space U] [NonarchimedeanGroup U] [LocallyCompactSpace U]
  [MeasurableSpace U] [BorelSpace U] (hU : IsClosed (U : Set G))
  {H : OpenSubgroup G} (hH : IsCompact (H : Set G))
  {a : G} (h : IsIwahoriContraction H U M Ubar a)
  (μ : Measure U) [μ.IsHaarMeasure]

include hU h in
/-- The unnormalized average over the radical trace of the Iwahori level is the
mass of that trace times the compact compression of the translated fixed vector.
This gives the averaging identity of VI.4.1(2) after scalar evaluation. -/
theorem integral_radicalTrace_mul_pow_eq (n : ℕ) (v : fixedVectors π H.toSubgroup)
    (L : V →ₗ[ℂ] ℂ) :
    (∫ u in {u : U | (u : G) ∈ H}, L (π ((u : G) * a ^ n) v) ∂μ) =
      (μ.real {u : U | (u : G) ∈ H} : ℂ) * L ((compressedAction π hπ H hH a ^ n) v : V) := by
  let D := Haar.compactOpenPreimage H U.subtype hU.isClosedEmbedding_subtypeVal
  have hD : IsCompact (D : Set U) :=
    Haar.compactOpenPreimage_isCompact H hH U.subtype hU.isClosedEmbedding_subtypeVal
  let τ := π.comp U.subtype
  let hτ : IsSmooth τ := isSmooth_comp U.subtype continuous_subtype_val hπ
  let w : V := π (a ^ n) v
  have horbit : Compact.orbit (π.comp H.toSubgroup.subtype) w =
      Compact.orbit (τ.comp D.toSubgroup.subtype) w := by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨u, hu, hk⟩ := exists_upper_translate π H U M Ubar h.factor (a ^ n)
        (fun x hx => (h.lower_pow n x hx).1) (fun x hx => (h.levi_pow n x hx).1)
        v.val v.property k.val k.property
      exact ⟨⟨⟨u, hu.2⟩, hu.1⟩, hk.symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨u.val.val, u.property⟩, rfl⟩
  have havg : Compact.averageMap τ hτ D hD w = ((compressedAction π hπ H hH a ^ n) v : V) := by
    rw [← h.compressedAction_pow π hπ hH n]
    exact Compact.orbitMean_eq_of_orbit_eq _ _ horbit.symm
  let e := HeckeAlgebra.normalizedIndicator μ D hD
  have hInt : L (Compact.averageMap τ hτ D hD w) = ∫ u, e u * L (τ u w) ∂μ := by
    rw [← heckeAction_normalizedIndicator_eq_compactAverage μ τ hτ ⟨D, hD⟩ w]
    exact integratedAction_dual μ τ hτ (HeckeAlgebra.toTestFunction μ e) w L
  let c : ℂ := μ.real (D : Set U)
  have hc : c ≠ 0 := HeckeAlgebra.compactOpen_complex_mass_ne_zero μ D hD
  have he (u : U) : c * (e u * L (τ u w)) = (D : Set U).indicator (fun u => L (τ u w)) u := by
    rw [HeckeAlgebra.normalizedIndicator_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    by_cases hu : u ∈ D <;> simp [hu]
  change (∫ u in (D : Set U), L (π ((u : G) * a ^ n) v) ∂μ) = _
  simp_rw [map_mul, Module.End.mul_apply]
  change (∫ u in (D : Set U), L (τ u w) ∂μ) = c * L ((compressedAction π hπ H hH a ^ n) v : V)
  rw [← integral_indicator D.isOpen.measurableSet, ← havg, hInt, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => (he u).symm)

end Langlands.HarishChandraSchwartz
