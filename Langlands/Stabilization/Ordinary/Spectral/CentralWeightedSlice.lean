import Langlands.Stabilization.Ordinary.Spectral.CentralOrbitalSection

/-! # Weighted orbital rows on compact tests modulo a central character -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Ordinary.Spectral

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {A : Type*} [AddCommGroup A] {D : HeightChart G A}
  {C : Subgroup G} [C.Normal] [MeasurableSpace C] [BorelSpace C]
  (χ : SmoothUnitaryCharacter C) (dc : Measure C) [dc.IsHaarMeasure]
  (hC : IsClosed (C : Set G)) (hc : C ≤ Subgroup.center G)
  (hD : ∀ b : A, IsCompact ((C : Set G) ∩ (fun g => D.linear (Additive.ofMul g)) ⁻¹' {b}))

theorem distribution_slice_average (b : A) (U : Distribution G)
    (hu : ∀ f, U (D.compactCut (point b) f) = U f) (f : SchwartzBruhat G) :
    Integrable (fun c : C => (χ c : ℂ) * U (TestFunction.leftTranslate c.val⁻¹ f)) dc ∧
    U (D.slice b (centralCompactAverage D χ dc hC hc hD f).val) =
      ∫ c : C, (χ c : ℂ) * U (TestFunction.leftTranslate c.val⁻¹ f) ∂dc := by
  let φ : cosetTests D (QuotientAddGroup.mk' (centralPeriods D C)) :=
    ⟨D.includeTest f, fun _ => ⟨f, fun _ _ => rfl⟩⟩
  obtain ⟨K, hK⟩ := exists_cosetKernel χ hD (isHeightProjection_mk D C) b φ
  have hk (c : C) : SchwartzBruhat.sliceFst K c =
      (χ c : ℂ) • D.compactCut (point b) (TestFunction.leftTranslate c.val⁻¹ f) := by
    apply Hecke.TestFunction.ext
    intro g
    change K (g, c) = (χ c : ℂ) * (point b (D.height g) *
      TestFunction.leftTranslate c.val⁻¹ f g)
    rw [hK, TestFunction.leftTranslate_apply, inv_inv, mul_left_comm]
    rfl
  have he : (fun c : C => (χ c : ℂ) * U (TestFunction.leftTranslate c.val⁻¹ f)) =
      ⇑(Distribution.partialApplyFst U K) := by
    funext c
    rw [Distribution.partialApplyFst_apply, hk, map_smul, hu, smul_eq_mul]
  rw [he]
  refine ⟨SchwartzBruhat.integrable _ _, ?_⟩
  have ht : D.slice b (centralCompactAverage D χ dc hC hc hD f).val =
      SchwartzBruhat.partialIntegral K dc := by
    apply Hecke.TestFunction.ext
    intro g
    change point b (D.height g) * (∫ c : C, (χ c : ℂ) * f (c.val * g) ∂dc) =
      ∫ c : C, K (g, c) ∂dc
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun c => (hK g c).symm)
  rw [ht, Distribution.distribution_partialIntegral]
  rfl

variable {J : Type*} (P : OrbitalChart D J) [SMul C J]
  (H : OrbitalTranslation P C) {S : Set J}
  (hS : ∀ j, ∃ (c : C) (k : J), k ∈ S ∧ c • k = j)

/-- Evaluate a compact weighted orbital row on the ordinary slice at its
ambient height. -/
def centralWeightedRow (b : A) :
    Dist P.compact →ₗ[ℂ] Dist (centralCompactTests P C χ.toMonoidHom S) :=
  (centralSliceMap P (H.central χ.toMonoidHom) hS b).dualMap

theorem centralWeightedRow_projection (b : A) (U : Dist P.compact)
    (hu : ∀ f, U (P.compact.classOf (D.compactCut (point b) f)) = U (P.compact.classOf f))
    (f : SchwartzBruhat G) :
    Integrable (fun c : C => (χ c : ℂ) *
      U (P.compact.classOf (TestFunction.leftTranslate c.val⁻¹ f))) dc ∧
    centralWeightedRow χ P H hS b U
      (centralOrbitalProjection H S χ dc hC hc hD (P.compact.classOf f)) =
      ∫ c : C, (χ c : ℂ) * U (P.compact.classOf (TestFunction.leftTranslate c.val⁻¹ f)) ∂dc :=
  distribution_slice_average χ dc hC hc hD b (U.comp P.compact.classOf) hu f

variable {M : Type*} [Group M] [TopologicalSpace M] {Z : Subgroup M}
  [MeasurableSpace Z] (ω : SmoothUnitaryCharacter Z) (dz : Measure Z)
  {ι : Type*} [SMul Z ι] {t : C → Z} (ht : MeasurePreserving t dc dz)
  (hχ : ∀ c, χ c = ω (t c))

/-- A row supported on the ambient height `b`, invariant under simultaneous
translation of the index and the test by the common central subgroup. -/
def IsWeightedSlice (t : C → Z) (b : A) (U : ι → Dist P.compact) (i : ι) : Prop :=
  (∀ f, U i (P.compact.classOf (D.compactCut (point b) f)) = U i (P.compact.classOf f)) ∧
  ∀ (c : C) f, U (t c • i) (P.compact.classOf (TestFunction.leftTranslate c.val f)) =
    U i (P.compact.classOf f)

omit [C.Normal] [MeasurableSpace C] [BorelSpace C] [MeasurableSpace Z]
  [SMul C J] [TopologicalSpace M] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] in
theorem IsWeightedSlice.sub {b : A} {U W : ι → Dist P.compact} {i : ι}
    (hu : IsWeightedSlice P t b U i) (hw : IsWeightedSlice P t b W i) :
    IsWeightedSlice P t b (U - W) i := by
  constructor
  · intro f
    simp only [Pi.sub_apply, LinearMap.sub_apply, hu.1, hw.1]
  · intro c f
    simp only [Pi.sub_apply, LinearMap.sub_apply, hu.2, hw.2]

include ht hχ in
theorem centralWeightedRow_transfer (b : A) (U : ι → Dist P.compact) (i : ι)
    (hu : IsWeightedSlice P t b U i)
    (x : P.compact.Q) (hi : Integrable (fun z : Z => (ω z : ℂ) * U (z • i) x) dz) :
    centralWeightedRow χ P H hS b (U i) (centralOrbitalProjection H S χ dc hC hc hD x) =
      ∫ z : Z, (ω z : ℂ) * U (z • i) x ∂dz := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  refine (centralWeightedRow_projection χ dc hC hc hD P H hS b (U i) hu.1 f).2.trans ?_
  change _ = ∫ z : Z, (ω z : ℂ) * U (z • i) (P.compact.classOf f) ∂dz
  have he : AEStronglyMeasurable
      (fun z : Z => (ω z : ℂ) * U (z • i) (P.compact.classOf f)) (Measure.map t dc) :=
    by rw [ht.map_eq]; exact hi.aestronglyMeasurable
  rw [← ht.map_eq, integral_map ht.measurable.aemeasurable he]
  apply integral_congr_ae
  filter_upwards with c
  have he' : TestFunction.leftTranslate c.val (TestFunction.leftTranslate c.val⁻¹ f) = f := by
    apply Hecke.TestFunction.ext
    intro g
    simp
  rw [hχ, ← hu.2 c, he']

end Langlands.Stabilization.Ordinary.Spectral
