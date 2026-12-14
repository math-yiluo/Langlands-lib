import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Cutoffs on the units of a real algebra -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
open scoped Classical

namespace Langlands.Global.WeilSiegel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

private theorem isOpen_unit_locus : IsOpen {a : A | IsUnit a} := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.isOpen_range

/-- Along any scalar line only finitely many translates can be singular. -/
theorem finite_singular_shifts (a : A) : {t : ℝ | ¬IsUnit (algebraMap ℝ A t + a)}.Finite := by
  apply (Module.End.finite_spectrum (Algebra.lmul ℝ A (-a))).subset
  intro t ht
  rw [spectrum.mem_iff, ← (Algebra.lmul ℝ A).commutes, ← map_sub,
    Algebra.lmul_isUnit_iff, sub_neg_eq_add]
  exact ht

/-- A coordinate admitting scalar translations is a unit almost everywhere
for any s-finite translation invariant measure. -/
theorem ae_unit_of_scalar_translations {Z : Type*} [AddGroup Z] [MeasurableSpace Z]
    [MeasurableAdd Z] [MeasurableSpace A] [BorelSpace A] (μ : Measure Z)
    [SFinite μ] [IsAddLeftInvariant μ] (p : Z → A) (hp : Measurable p)
    (lift : ℝ → Z) (hl : ∀ t z, p (lift t + z) = algebraMap ℝ A t + p z) :
    ∀ᵐ z ∂μ, IsUnit (p z) := by
  have hm : MeasurableSet {x : Z × ℝ | IsUnit (algebraMap ℝ A x.2 + p x.1)} :=
    isOpen_unit_locus.measurableSet.preimage
      (((continuous_algebraMap ℝ A).measurable.comp measurable_snd).add (hp.comp measurable_fst))
  have he : ∀ᵐ z ∂μ, ∀ᵐ t : ℝ, IsUnit (algebraMap ℝ A t + p z) :=
    ae_of_all _ fun z => ae_iff.mpr ((finite_singular_shifts (p z)).measure_zero _)
  obtain ⟨t, ht⟩ := ((ae_ae_comm hm).mp he).exists
  have ht' : ∀ᵐ z ∂μ, IsUnit (p (lift t + z)) := by simpa only [hl] using ht
  have h := measurePreserving_add_left μ (lift t)
  rw [← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable (isOpen_unit_locus.measurableSet.preimage hp)).mpr ht'

/-- A continuous cutoff equal to zero near the nonunits. -/
def unitCutoff (n : ℕ) (a : A) : ℝ :=
  if {x : A | ¬IsUnit x}.Nonempty then
    min 1 (max 0 (n * infDist a {x : A | ¬IsUnit x} - 1))
  else min 1 (n : ℝ)

section
omit [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

theorem unitCutoff_mem (n : ℕ) (a : A) : unitCutoff n a ∈ Icc (0 : ℝ) 1 := by
  unfold unitCutoff
  split <;> exact ⟨by positivity, min_le_left _ _⟩

@[simp] theorem unitCutoff_zero (a : A) : unitCutoff 0 a = 0 := by
  simp [unitCutoff]

theorem continuous_unitCutoff (n : ℕ) : Continuous (unitCutoff n (A := A)) := by
  unfold unitCutoff
  split
  · exact continuous_const.min (continuous_const.max
      ((continuous_const.mul (continuous_infDist_pt _)).sub continuous_const))
  · exact continuous_const

theorem tsupport_unitCutoff (n : ℕ) : tsupport (unitCutoff n (A := A)) ⊆ {a | IsUnit a} := by
  intro a ha
  by_contra hn
  let S := {x : A | ¬IsUnit x}
  have hs : S.Nonempty := ⟨a, hn⟩
  have hsub : tsupport (unitCutoff n (A := A)) ⊆ {x | 1 ≤ n * infDist x S} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_const.mul (continuous_infDist_pt _)))
    intro x hx
    by_contra h
    apply hx
    change ¬1 ≤ (n : ℝ) * infDist x S at h
    rw [unitCutoff, ite_eq_left hs, max_eq_left (sub_nonpos.mpr (not_le.mp h).le), min_eq_right zero_le_one]
  have h : 1 ≤ (n : ℝ) * infDist a S := hsub ha
  simp [infDist_zero_of_mem (show a ∈ S from hn)] at h
  exact (not_le.mpr zero_lt_one) h

end

theorem unitCutoff_eventually {a : A} (ha : IsUnit a) : ∀ᶠ n in atTop, unitCutoff n a = 1 := by
  let S := {x : A | ¬IsUnit x}
  by_cases hs : S.Nonempty
  · have hc : IsClosed S := isOpen_unit_locus.isClosed_compl
    have hd := (hc.notMem_iff_infDist_pos hs).mp (show a ∉ S from not_not.mpr ha)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / infDist a S))] with n hn
    unfold unitCutoff
    rw [ite_eq_left hs, min_eq_left]
    exact le_trans (by linarith [(div_le_iff₀ hd).mp hn] : 1 ≤ n * infDist a S - 1) (le_max_right _ _)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [unitCutoff, ite_eq_right hs, min_eq_left]
    exact_mod_cast hn

end Langlands.Global.WeilSiegel
