import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Shimura.Unitary.UnitaryLastRowFibration

/-!
# Haar measure and the unitary last row map

The last row of a Haar-distributed unitary matrix has the normalized sphere
measure. Averaging over the upper-left block gives the mass of a product of a
subset of that block and a section of the last row map.
-/

open Matrix MeasureTheory Metric Set
open Langlands.Archimedean Langlands.Archimedean.ComplexDuality
open scoped ENNReal Langlands.Archimedean.ComplexDuality

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

local notation "U" k:max => Matrix.unitaryGroup (Fin k) ℂ
local notation "S" k:max => sphere (0 : EuclideanSpace ℂ (Fin k)) 1

/-- Identify unitary matrices with the unitary subgroup of the matrix units. -/
def unitaryMatrixUnitsEquiv (k : ℕ) : U k ≃ₜ* unitaryCompact ℂ k where
  toFun g := ⟨Unitary.toUnits g, g.prop⟩
  invFun g := ⟨g.val.val, g.prop⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' g h := Subtype.ext (Unitary.toUnits.map_mul g h)
  continuous_toFun := continuous_unitary_toUnits.subtype_mk _
  continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

private local instance (k : ℕ) : CompactSpace (U k) :=
  (unitaryMatrixUnitsEquiv k).toHomeomorph.symm.compactSpace

private local instance (k : ℕ) : SecondCountableTopology (U k) := by
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

variable {m : ℕ} [MeasurableSpace (U (m + 1))] [BorelSpace (U (m + 1))]

/-- The last row pushforward of Haar is proportional to sphere measure, with
the same total mass as the original Haar measure. -/
theorem measure_preimage_unitaryLastRowSphere (μ : Measure (U (m + 1))) [μ.IsHaarMeasure]
    {C : Set (S (m + 1))} (hC : MeasurableSet C) :
    μ (unitaryLastRowSphere ⁻¹' C) =
      μ univ / (harrisBoundarySphereMeasure (m + 1)) univ *
        (harrisBoundarySphereMeasure (m + 1)) C := by
  let e := unitaryMatrixUnitsEquiv (m + 1)
  let ν := Measure.map e μ
  let τ := unitaryHaar (m + 1)
  have heMeas : Measurable (e : U (m + 1) → unitaryCompact ℂ (m + 1)) := e.continuous.measurable
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let : τ.IsHaarMeasure := inferInstanceAs (unitaryHaar (m + 1)).IsHaarMeasure
  let : IsProbabilityMeasure τ := inferInstanceAs (IsProbabilityMeasure (unitaryHaar (m + 1)))
  have hνmass : ν univ = μ univ := by
    change (μ.map e) univ = _
    rw [Measure.map_apply heMeas MeasurableSet.univ, preimage_univ]
  have hν := Measure.isMulInvariant_eq_smul_of_compactSpace ν τ
  have hνscaled : ν = (Measure.haarScalarFactor ν τ : ℝ≥0∞) • τ := hν
  have hscale : (Measure.haarScalarFactor ν τ : ℝ≥0∞) = μ univ := by
    calc
      (Measure.haarScalarFactor ν τ : ℝ≥0∞) =
          ((Measure.haarScalarFactor ν τ : ℝ≥0∞) • τ) univ := by
        rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      _ = ν univ := congrArg (fun η : Measure (unitaryCompact ℂ (m + 1)) => η univ) hνscaled.symm
      _ = μ univ := hνmass
  have hν' : ν = μ univ • τ := hνscaled.trans (congrArg (· • τ) hscale)
  have he (g : U (m + 1)) : harrisBoundaryLastRow (e g) = unitaryLastRowSphere g := rfl
  have hlast : Measurable (harrisBoundaryLastRow (m := m)) := by
    have hc : harrisBoundaryLastRow = unitaryLastRowSphere ∘ e.symm := by
      funext g
      change harrisBoundaryLastRow g = unitaryLastRowSphere (e.symm g)
      rw [← he, e.apply_symm_apply]
    rw [hc]
    exact ((continuous_unitaryLastRowSphere m).comp e.symm.continuous).measurable
  have hrow :
      τ (harrisBoundaryLastRow ⁻¹' C) =
        ((harrisBoundarySphereMeasure (m + 1)) univ)⁻¹ *
          (harrisBoundarySphereMeasure (m + 1)) C := by
    have h := lintegral_harrisBoundaryLastRow_eq (measurable_const.indicator hC :
      Measurable (C.indicator (fun _ => (1 : ℝ≥0∞))))
    rw [lintegral_indicator_const_comp hlast hC, lintegral_indicator_const hC, one_mul, one_mul] at h
    exact h
  change μ (e ⁻¹' (harrisBoundaryLastRow ⁻¹' C)) = _
  rw [← Measure.map_apply heMeas (hC.preimage hlast)]
  change ν (harrisBoundaryLastRow ⁻¹' C) = _
  rw [hν', Measure.smul_apply, smul_eq_mul, hrow, div_eq_mul_inv, mul_assoc]

variable [MeasurableSpace (U m)] [BorelSpace (U m)]

/-- The mass of a measurable product of a set in the upper-left unitary block
and a section of the last row map. -/
theorem measure_unitaryLastRowImage2
    (η : Measure (U m)) [η.IsHaarMeasure]
    (μ : Measure (U (m + 1))) [μ.IsHaarMeasure]
    {T : Type*} (s : T → U (m + 1)) (B : Set (U m)) (D : Set T)
    (hD : InjOn (unitaryLastRowSphere ∘ s) D)
    (hC : MeasurableSet ((unitaryLastRowSphere ∘ s) '' D))
    (hA : MeasurableSet (Set.image2 (fun a x => unitaryLastRowBlock m a * s x) B D)) :
    η univ * μ (Set.image2 (fun a x => unitaryLastRowBlock m a * s x) B D) =
      η B * (μ univ / (harrisBoundarySphereMeasure (m + 1)) univ *
        (harrisBoundarySphereMeasure (m + 1)) ((unitaryLastRowSphere ∘ s) '' D)) := by
  let q := unitaryLastRowSphere (m := m)
  let block := unitaryLastRowBlock m
  let A := Set.image2 (fun a x => block a * s x) B D
  let C := (q ∘ s) '' D
  let : η.IsMulRightInvariant := CompactFactorization.isMulRightInvariant_of_compactSpace η
  let f := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hAm : MeasurableSet A := hA
  have hinner (g : U (m + 1)) :
      (∫⁻ a, f (block a * g) ∂η) = (q ⁻¹' C).indicator (fun _ => η B) g := by
    have hmul : Measurable (fun a => block a * g) := block.continuous.measurable.mul_const g
    change (∫⁻ a, A.indicator (fun _ => (1 : ℝ≥0∞)) (block a * g) ∂η) = _
    rw [lintegral_indicator_const_comp hmul hAm, one_mul]
    by_cases hgC : g ∈ q ⁻¹' C
    · rw [indicator_of_mem hgC]
      obtain ⟨x, hx, hxg⟩ := hgC
      obtain ⟨a₀, hg⟩ := (unitaryLastRowSphere_eq_iff g (s x)).mp hxg.symm
      have hpre : (fun a => block a * g) ⁻¹' A = (fun a => a * a₀) ⁻¹' B := by
        ext a
        change (block a * g ∈ A) ↔ a * a₀ ∈ B
        rw [hg, ← mul_assoc, ← map_mul]
        constructor
        · rintro ⟨b, hb, y, hy, heq⟩
          have hyx : (q ∘ s) y = (q ∘ s) x := by
            simpa only [Function.comp_apply, q, block, unitaryLastRowSphere_block_mul] using
              congrArg q heq
          have h := hD hy hx hyx
          subst y
          rw [← unitaryLastRowBlock_injective m (mul_right_cancel heq)]
          exact hb
        · intro ha
          exact ⟨a * a₀, ha, x, hx, rfl⟩
      rw [hpre, measure_preimage_mul_right]
    · rw [indicator_of_notMem hgC]
      have hpre : (fun a => block a * g) ⁻¹' A = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro a ⟨b, _, x, hx, heq⟩
        apply hgC
        refine ⟨x, hx, ?_⟩
        simpa only [Function.comp_apply, q, block, unitaryLastRowSphere_block_mul] using
          congrArg q heq
      rw [hpre, measure_empty]
  have hf : Measurable (fun z : U m × U (m + 1) => f (block z.1 * z.2)) :=
    (measurable_const.indicator hAm).comp
      ((block.continuous.measurable.comp measurable_fst).mul measurable_snd)
  calc
    η univ * μ A = ∫⁻ a, ∫⁻ g, f (block a * g) ∂μ ∂η := by
      simp only [lintegral_mul_left_eq_self, f, lintegral_indicator_const hAm, one_mul,
        lintegral_const, mul_comm]
    _ = ∫⁻ g, ∫⁻ a, f (block a * g) ∂η ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ g, (q ⁻¹' C).indicator (fun _ => η B) g ∂μ := lintegral_congr hinner
    _ = _ := by
      rw [lintegral_indicator_const (hC.preimage (continuous_unitaryLastRowSphere m).measurable),
        measure_preimage_unitaryLastRowSphere μ hC]

end

end Langlands.Shimura
