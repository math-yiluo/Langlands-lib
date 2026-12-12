import Langlands.HarmonicAnalysis.UnitConjugation.LieConjugationSliceSubmersion
import Langlands.HarmonicAnalysis.UnitConjugation.LieSlicePrincipalAveraging
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity
import Langlands.HarmonicAnalysis.Distribution.OpenChartPushforward
import Langlands.HarmonicAnalysis.Distribution.HaarTensorFactorization
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! # Volume pushforward and invariant distributions on Lie algebra slices -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Hecke.TestFunction (pullback)
open scoped NNReal ENNReal

universe u v

section Pushforward

variable {F : Type u} [NontriviallyNormedField F] [ProperSpace F] [CompleteSpace F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsUltrametricDist A]
  [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  (B : Subalgebra F A) (U : Set B)
  [MeasurableSpace B] [BorelSpace B]

/-- The Lie algebra conjugation submersion pushes product tests to tests for the specified
additive Haar measure, using unit-group Haar and slice additive Haar at the source. -/
def LieSliceVolumePushforwardStatement (μ : Measure A) [μ.IsAddHaarMeasure] (ν : Measure B)
    [ν.IsAddHaarMeasure] (μG : Measure Aˣ) [μG.IsHaarMeasure] : Prop :=
  have := ‹CompleteSpace F›
  have := ‹ProperSpace F›
  have := ‹FiniteDimensional F A›
  have := ‹IsUltrametricDist A›
  have := ‹SecondCountableTopology A›
  have := ‹BorelSpace A›
  have := ‹BorelSpace Aˣ›
  have := ‹BorelSpace B›
  IsOpen U → (∀ y ∈ U, B.toSubmodule ⊔ LinearMap.range (adjointEndomorphism F y.val) = ⊤) →
  ∃ P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ] SchwartzBruhat A,
    SchwartzBruhat.IsTestPushforward (μG.prod (ν.comap Subtype.val)) μ
      (lieConjugationOnSlice B U) P

theorem lieSliceVolumePushforward (μ : Measure A) [μ.IsAddHaarMeasure]
    (ν : Measure B) [ν.IsAddHaarMeasure] (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (hval : IsOpenEmbedding (Units.val : Aˣ → A)) :
    LieSliceVolumePushforwardStatement B U μ ν μG := by
  intro hU hspan
  let ι : Aˣ × U → A × B := Prod.map Units.val Subtype.val
  have hi : IsOpenEmbedding ι := hval.prodMap hU.isOpenEmbedding_subtypeVal
  let e := hi.isEmbedding.toHomeomorph
  let r := μ.comap (Units.val : Aˣ → A)
  let s := ν.comap (Subtype.val : U → B)
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace B := FiniteDimensional.proper F B
  have : LocallyCompactSpace Aˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Aˣ := hval.isEmbedding.secondCountableTopology
  have : TotallyDisconnectedSpace Aˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : SecondCountableTopology B := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology U := IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace U := hU.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts s := IsFiniteMeasureOnCompacts.comap' ν
    continuous_subtype_val hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have : SFinite s := inferInstance
  have hprod : (μ.prod ν).comap ι = r.prod s := by
    have hg := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
    have hf := hval.measurableEmbedding
    apply (hf.prodMap hg).map_injective
    change ((μ.prod ν).comap ι).map ι = (r.prod s).map ι
    rw [hi.measurableEmbedding.map_comap, ← map_prod_map _ _ hf.measurable hg.measurable,
      hf.map_comap, hg.map_comap, range_prodMap, prod_restrict]
  let f := lieConjugationMap B
  have hd (z : A × B) (hz : z ∈ range ι) :
      ∃ d : A × B →L[F] A, HasStrictFDerivAt f d z ∧ Surjective d := by
    obtain ⟨⟨g, y⟩, rfl⟩ := hz
    exact lieConjugationMap_submersive B g y.val (hspan y.val y.property)
  have hfc : ContinuousOn f (range ι) := fun z hz => by
    obtain ⟨d, hd, _⟩ := hd z hz
    exact hd.continuousAt.continuousWithinAt
  let : IsUltrametricDist B := IsUltrametricDist.subtype (fun x : A => x ∈ B)
  let : IsUltrametricDist (A × B) := ⟨fun a b c => by
    simpa only [Prod.dist_eq, max_assoc, max_comm, max_left_comm] using
      max_le_max (dist_triangle_max a.1 b.1 c.1) (dist_triangle_max a.2 b.2 c.2)⟩
  obtain ⟨P, hP⟩ := SchwartzBruhat.exists_testPushforward_of_additiveSubmersion
    (μ.prod ν) μ hi.isOpen_range f hfc hd
  let Q := P.comp (pullback e.symm).toLinearMap
  have hQ : SchwartzBruhat.IsTestPushforward (r.prod s) μ (lieConjugationOnSlice B U) Q := by
    intro φ ψ
    change (∫ y, P (pullback e.symm φ) y * ψ y ∂μ) = _
    rw [hP _ ψ]
    let j : range ι → A × B := Subtype.val
    have hjMap : (r.prod s).map e.toMeasurableEquiv = (μ.prod ν).comap j := by
      rw [← hprod]
      change ((μ.prod ν).comap (j ∘ e.toMeasurableEquiv)).map e.toMeasurableEquiv = _
      rw [← Measure.comap_comap (fun _ hB => e.toMeasurableEquiv.measurableSet_image.mpr hB)
        Subtype.val_injective (fun _ hB =>
          hi.isOpen_range.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hB),
        e.toMeasurableEquiv.measurableEmbedding.map_comap,
        e.toMeasurableEquiv.surjective.range_eq, restrict_univ]
    rw [← hjMap, e.toMeasurableEquiv.measurableEmbedding.integral_map]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      change φ (e.symm (e x)) * ψ (f (ι x)) = φ x * ψ (lieConjugationOnSlice B U x)
      rw [e.symm_apply_apply]
      exact congrArg (fun y => φ x * ψ y) (lieConjugationMap_unit B x.1 x.2.val)
  obtain ⟨w, hw, _, hHaar⟩ := unitHaarDensity hval μ
  let η := r.withDensity (fun x => (w x : ℝ≥0∞))
  let : η.IsHaarMeasure := hHaar
  let c := Measure.haarScalarFactor μG η
  let v := LocallyConstant.const Aˣ c * w
  have hμ : μG = r.withDensity (fun x => (v x : ℝ≥0∞)) := by
    rw [Measure.isMulLeftInvariant_eq_smul μG η, ← Measure.coe_nnreal_smul,
      ← withDensity_smul _ w.continuous.measurable.coe_nnreal_ennreal]
    congr 1
  let b : LocallyConstant (Aˣ × U) ℝ≥0 := v.comap ⟨Prod.fst, continuous_fst⟩
  obtain ⟨T, hT⟩ := hQ.exists_weighted b (LocallyConstant.const A 1) (fun _ => one_ne_zero)
  change SchwartzBruhat.IsTestPushforward ((r.prod s).withDensity (fun z => (v z.1 : ℝ≥0∞)))
    (μ.withDensity fun _ => 1) (lieConjugationOnSlice B U) T at hT
  have hOne : μ.withDensity (fun _ => 1) = μ := withDensity_one
  rw [← prod_withDensity_left v.continuous.measurable.coe_nnreal_ennreal, ← hμ, hOne] at hT
  exact ⟨T, hT⟩

end Pushforward

section Descent

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]
  [TopologicalSpace A] (B : Subalgebra F A) [IsTopologicalRing B]
  (U : Set B)
  (hInv : ∀ (g : Bˣ) (y : B), y ∈ U → conjugationHomeomorph g y ∈ U)

include hInv in
private theorem mem_slice_conjugation_iff (g : Bˣ) (y : B) :
    conjugationHomeomorph g y ∈ U ↔ y ∈ U := by
  refine ⟨fun h => ?_, hInv g y⟩
  have h' := hInv g⁻¹ _ h
  rwa [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one] at h'

variable [MeasurableSpace B] [BorelSpace B]

private theorem slice_conjugation_measurePreserving (hU : IsOpen U) (ν : Measure B) (g : Bˣ)
    (hg : MeasurePreserving (conjugationHomeomorph g) ν ν) :
    MeasurePreserving (conjugationHomeomorphOn U hInv g) (ν.comap Subtype.val)
      (ν.comap Subtype.val) := by
  let e := conjugationHomeomorphOn U hInv g
  let c := conjugationHomeomorph g
  let j : U → B := Subtype.val
  have hj := hU.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hpre : c ⁻¹' U = U := Set.ext (mem_slice_conjugation_iff B U hInv g)
  refine ⟨e.continuous.measurable, ?_⟩
  change (ν.comap j).map e = ν.comap j
  apply hj.map_injective
  rw [map_map hj.measurable e.continuous.measurable, show j ∘ e = c ∘ j from rfl,
    ← map_map hg.measurable hj.measurable, hj.map_comap, Subtype.range_coe, ← hpre,
    ← restrict_map hg.measurable hU.measurableSet, hg.map_eq, hpre]

variable [IsTopologicalRing A] [T2Space A] [LocallyCompactSpace A] [TotallyDisconnectedSpace A]
  [MeasurableSpace A] [BorelSpace A] [LocallyCompactSpace Aˣ] [TotallyDisconnectedSpace Aˣ]
  [SecondCountableTopology Aˣ] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- The volume pullback of a conjugation-invariant distribution factors as unit
Haar tensored with a distribution invariant under conjugation on the slice. -/
theorem exists_invariantSliceDistribution
    (hU : IsOpen U) (μ : Measure A) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (μG : Measure Aˣ) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (ν : Measure B) [SFinite (ν.comap (Subtype.val : U → B))]
    (hμ : ∀ g : Aˣ, MeasurePreserving (conjugationHomeomorph g) μ μ)
    (hν : ∀ g : Bˣ, MeasurePreserving (conjugationHomeomorph g) ν ν)
    (p : Aˣ × U → A) (hp : ∀ z, p z = conjugationHomeomorph z.1 z.2.val.val)
    (P : SchwartzBruhat (Aˣ × U) →ₗ[ℂ] SchwartzBruhat A)
    (hP : SchwartzBruhat.IsTestPushforward (μG.prod (ν.comap Subtype.val)) μ p P)
    (D : Distribution A) (hD : IsConjugationInvariant D) :
    ∃ T : Distribution U, D.comp P = Distribution.tensor (Distribution.ofMeasure μG) T ∧
      ∀ g : Bˣ, Distribution.pushforward (conjugationHomeomorphOn U hInv g) T = T := by
  let ρ := ν.comap (Subtype.val : U → B)
  let Q := D.comp P
  have hLeft : Distribution.IsLeftInvariantInFirstFactor Q := by
    intro a
    let e := (Homeomorph.mulLeft a).prodCongr (Homeomorph.refl U)
    have he : MeasurePreserving e (μG.prod ρ) (μG.prod ρ) :=
      (measurePreserving_mul_left μG a).prod (MeasurePreserving.id ρ)
    have hcomp (z : Aˣ × U) : p (e z) = conjugationHomeomorph a (p z) := by
      rw [hp, hp]
      exact conjugationHomeomorph_mul a z.1 z.2.val.val
    ext f
    change D (P (pullback e f)) = D (P f)
    rw [hP.pullback (μG.prod ρ) μ e (conjugationHomeomorph a) he (hμ a) hcomp,
      ← Distribution.pushforward_apply, hD a]
  obtain ⟨T, hT, _⟩ := Distribution.haarTensorFactorization μG Q hLeft
  refine ⟨T, hT, fun g => ?_⟩
  let j := Units.map B.val.toMonoidHom g
  let e := (Homeomorph.mulRight j⁻¹).prodCongr (conjugationHomeomorphOn U hInv g)
  apply Distribution.pushforward_eq_of_haarTensor_symmetry μG hT j⁻¹
  have he : MeasurePreserving e (μG.prod ρ) (μG.prod ρ) :=
    (measurePreserving_mul_right μG j⁻¹).prod
      (slice_conjugation_measurePreserving B U hInv hU ν g (hν g))
  have hcomp (z : Aˣ × U) : p (e z) = (Homeomorph.refl A) (p z) := by
    rw [hp, hp]
    change conjugationHomeomorph (z.1 * j⁻¹) (conjugationHomeomorph j z.2.val.val) =
      conjugationHomeomorph z.1 z.2.val.val
    rw [← conjugationHomeomorph_mul, inv_mul_cancel_right]
  ext f
  change D (P (pullback e f)) = D (P f)
  rw [hP.pullback (μG.prod ρ) μ e (Homeomorph.refl A) he (MeasurePreserving.id μ) hcomp]
  congr 1

end Descent

end Langlands.HarmonicAnalysis.UnitConjugation
