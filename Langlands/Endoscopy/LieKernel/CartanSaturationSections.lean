import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Mathlib.MeasureTheory.Measure.Prod

/-! # Product estimates for images of open sections -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open Set MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

/-- A fibrewise estimate for a relation on the second factor. The relation
and its images need not be measurable. -/
lemma prod_le_of_sections {Z X Y : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace Z] [OpensMeasurableSpace X]
    (ρ : Measure Z) (ν : Measure X) [SFinite ν] (σ : Measure Y) [SFinite σ]
    (R : X → Y → Prop) (B : Set (Z × X)) (hB : IsOpen B) (C : Set (Z × Y))
    (hC : ∀ p ∈ C, ∃ x, (p.1, x) ∈ B ∧ R x p.2) (a : ℝ≥0∞)
    (h : ∀ z, σ {y | ∃ x, (z, x) ∈ B ∧ R x y} ≤ a * ν (Prod.mk z ⁻¹' B)) :
    (ρ.prod σ) C ≤ a * (ρ.prod ν) B := by
  let U (V : Set X) := interior {z : Z | ∀ x ∈ V, (z, x) ∈ B}
  let S (V : Set X) := {y : Y | ∃ x ∈ V, R x y}
  let M := ⋃ V ∈ countableBasis X, U V ×ˢ toMeasurable σ (S V)
  have hM : MeasurableSet M := MeasurableSet.biUnion (countable_countableBasis X)
    (fun V _ => isOpen_interior.measurableSet.prod (measurableSet_toMeasurable _ _))
  have hsub : C ⊆ M := by
    rintro ⟨z, y⟩ hp
    obtain ⟨x, hx, hr⟩ := hC _ hp
    obtain ⟨W, A, hW, hA, hz, hx', hw⟩ := isOpen_prod_iff.mp hB z x hx
    obtain ⟨V, hv, hxv, hva⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open hx' hA
    refine mem_iUnion₂.mpr ⟨V, hv, ?_, subset_toMeasurable σ (S V) ⟨x, hxv, hr⟩⟩
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hW.mem_nhds hz)
      (fun z' hz' x' hx' => hw ⟨hz', hva hx'⟩))
  refine (measure_mono hsub).trans ?_
  rw [Measure.prod_apply hM, Measure.prod_apply hB.measurableSet,
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hB.measurableSet)]
  refine lintegral_mono fun z => le_trans ?_ (h z)
  let I := {V ∈ countableBasis X | z ∈ U V}
  have hi : I.Countable := (countable_countableBasis X).mono (sep_subset _ _)
  have hz : Prod.mk z ⁻¹' M ⊆ ⋃ V ∈ I, toMeasurable σ (S V) := by
    intro y hy
    obtain ⟨V, hv, hz', hy'⟩ := mem_iUnion₂.mp (show (z, y) ∈ M from hy)
    exact mem_iUnion₂.mpr ⟨V, ⟨hv, hz'⟩, hy'⟩
  refine (measure_mono hz).trans ?_
  rw [measure_biUnion_toMeasurable hi S]
  apply measure_mono
  refine iUnion₂_subset fun V hv y hy => ?_
  obtain ⟨x, hx, hr⟩ := hy
  exact ⟨x, interior_subset hv.2 x hx, hr⟩

/-- Transport of outer measures through a linear equivalence between finite
 dimensional spaces, up to a fixed Haar normalization. -/
lemma preimage_volume {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {V W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V]
    [MeasurableSpace V] [BorelSpace V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] [TopologicalSpace W] [IsModuleTopology F W]
    [MeasurableSpace W] [BorelSpace W]
    (μ : Measure V) [μ.IsAddHaarMeasure] (ν : Measure W) [ν.IsAddHaarMeasure]
    (e : V ≃ₗ[F] W) : ∃ c : ℝ≥0, ∀ S : Set W, μ (e ⁻¹' S) = (c : ℝ≥0∞) * ν S := by
  obtain ⟨c, -, h⟩ := HarmonicAnalysis.exists_map_eq_smul μ ν e
  let f : V ≃ᵐ W :=
    { e.toEquiv with
      measurable_toFun := (HarmonicAnalysis.continuous_of_linearMap' e.toLinearMap).measurable
      measurable_invFun := (HarmonicAnalysis.continuous_of_linearMap' e.symm.toLinearMap).measurable }
  refine ⟨c, fun S => ?_⟩
  change μ (f ⁻¹' S) = _
  rw [← f.map_apply S, show μ.map f = c • ν from h, Measure.smul_apply,
    ENNReal.smul_def, smul_eq_mul]

end Langlands.Endoscopy.LieKernel.CartanSaturation
