import Langlands.Stabilization.Ordinary.Spectral.SourceTraceAverage
import Langlands.Stabilization.Geometric.LocalSourceTests

/-! # Compact representatives and regular stable orbital sums -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2300000

open CategoryTheory MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped CategoryTheory.MonObj Classical Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected
open Langlands.HarmonicAnalysis Langlands.Hecke Langlands.BaseChange
open Langlands.Stabilization.Local Langlands.Stabilization.Local.HeightChart
open Langlands.Stabilization.Geometric Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Stabilization.Local.Weighted

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralTranslation

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)

/-- Select the height used by the full trace for each central period class. -/
def sourceSectionHeights : Set (HeightImage X.α) :=
  {y | ordinaryLogEquiv X.D.reductive hα y =
    (sourceHeightProjection C (ordinaryLogEquiv X.D.reductive hα y)).out}

theorem mem_sourceSectionHeights (x : rationalPoints X.G) :
    (twistedHeight X.α).height x ∈ sourceSectionHeights C hα ↔
      (ordinaryChart X.D.reductive).height x = (sourceHeightClass C x).out := by
  simp only [sourceSectionHeights, Set.mem_ofPred_eq, ordinaryLogEquiv_height]
  rfl

theorem sourceHeightClass_period_mul (z : C.Z) (x : rationalPoints X.G) :
    sourceHeightClass C (z.val * x) = sourceHeightClass C x := by
  exact ((sourceHeightProjection_spec C _ _).mpr ⟨z, (height_mul_left _ _ _).symm⟩).symm

theorem sourceHeightSection : HeightSection (twistedHeight X.α) C.Z (sourceSectionHeights C hα) where
  covers x := by
    have he : sourceHeightClass C x = sourceHeightProjection C (sourceHeightClass C x).out :=
      (Quotient.out_eq _).symm
    obtain ⟨z, hz⟩ := (sourceHeightProjection_spec C _ _).mp he
    refine ⟨z, (mem_sourceSectionHeights C hα _).mpr ?_⟩
    rw [sourceHeightClass_period_mul, height_mul_left]
    exact hz
  unique x hx z hz := by
    rw [mem_sourceSectionHeights, sourceHeightClass_period_mul] at hz
    rw [mem_sourceSectionHeights] at hx
    apply (ordinaryLogEquiv X.D.reductive hα).injective
    rw [ordinaryLogEquiv_height, ordinaryLogEquiv_height, hz, hx]

theorem sourceRepresentativeTest_apply (f : C.compactTests) (x : rationalPoints X.G) :
    sourceRepresentativeTest C hα f x =
      if (ordinaryChart X.D.reductive).height x = (sourceHeightClass C x).out then f.val.val x else 0 := by
  let L : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] ℂ :=
    (LinearMap.proj x).comp (schwartzBruhatSubmodule _).subtype
  refine (L.toAddMonoidHom.map_finsum (sourceClassSlice_finite C hα f)).trans ?_
  change (∑ᶠ q, sourceClassSlice C hα q f x) = _
  rw [finsum_eq_single _ (sourceHeightClass C x), sourceClassSlice_apply]
  · simp [point, ite_mul]
  intro q hq
  have hn : (ordinaryChart X.D.reductive).height x ≠ q.out := by
    intro he
    exact hq ((congrArg (sourceHeightProjection C) he).trans (Quotient.out_eq q)).symm
  rw [sourceClassSlice_apply]
  simp [point, hn]

theorem sourceRepresentativeTest_eq : sourceRepresentativeTest C hα =
    C.sectionTest (sourceHeightSection C hα) := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext x
  change sourceRepresentativeTest C hα f x =
    (sourceSectionHeights C hα).indicator (fun _ => (1 : ℂ)) ((twistedHeight X.α).height x) * f.val.val x
  rw [sourceRepresentativeTest_apply, Set.indicator_apply, mem_sourceSectionHeights]
  simp [ite_mul]

theorem normalizedSourceAverage_representative (dz : Measure C.Z) [dz.IsHaarMeasure]
    (f : C.compactTests) : normalizedSourceAverage C dz (sourceRepresentativeTest C hα f) = f := by
  let _ : C.Z.Normal := Subgroup.normal_of_le_center (sourceCentre_central C)
  let D := ordinaryChart X.D.reductive
  have hD := compact_central_valuation_fibre X.D.reductive (sourceCentre_closed C) (sourceCentre_central C)
  let m := dz.real (shiftFibre D C.Z 0 0)
  have hm : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shiftFibre_mass_pos dz hD).ne'
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let b := (sourceHeightClass C x).out
  have he : sourceHeightProjection C (D.height x) = sourceHeightProjection C b := (Quotient.out_eq _).symm
  change (m : ℂ)⁻¹ * (∫ z : C.Z, (C.ζ z : ℂ) * sourceRepresentativeTest C hα f (z.val * x) ∂dz) = f.val.val x
  have hf : (fun z : C.Z => (C.ζ z : ℂ) * sourceRepresentativeTest C hα f (z.val * x)) =
      (shiftFibre D C.Z (D.height x) b).indicator (fun _ => f.val.val x) := by
    funext z
    rw [sourceRepresentativeTest_apply, sourceHeightClass_period_mul, height_mul_left, mul_ite,
      (mem_centralCompact.mp f.property).1.mul_left, mul_zero, Set.indicator_apply]
    exact if_congr Iff.rfl rfl rfl
  rw [hf, integral_indicator_const _ (isCompact_shiftFibre D hD _ _).measurableSet,
    shiftFibre_mass D dz (sourceHeightProjection_spec C) he, Complex.real_smul, inv_mul_cancel_left₀ hm]

variable (H : SourceHeight X) (R : StableSource X)

/-- The joint kernel of regular stable orbital sums on compact representatives. -/
def sourceStableNull : Submodule ℂ C.compactTests :=
  (stableKernel X.tests (sourceRows X R)).comap (X.tests.classOf.comp (sourceRepresentativeTest C hα))

theorem mem_sourceStableNull (f : C.compactTests) : f ∈ sourceStableNull C hα R ↔
    ∀ p : X.tests.Index, (H.stable R).eval p (C.values (C.includeCompact f)) = 0 := by
  rw [sourceStableNull, Submodule.mem_comap, sourceRepresentativeTest_eq]
  exact C.section_stable _ H R f

include H in
theorem mem_sourceStableNull_slices (f : C.compactTests) : f ∈ sourceStableNull C hα R ↔
    ∀ y, C.sliceClass y f ∈ stableKernel X.tests (sourceRows X R) := by
  rw [mem_sourceStableNull C hα H, C.slice_stable H R]

include H in
theorem sourceUnsZero_eq {Z J : Type} (T : TranslatedUnipotent X Z J) :
    C.unsZeroTests T R = C.zeroTests T ⊓ sourceStableNull C hα R := by
  ext f
  rw [C.mem_unsZeroTests T H R, Submodule.mem_inf, mem_sourceStableNull C hα H]

theorem fullSourceRow_stable (δ : stableDual X.tests (sourceRows X R)) :
    sourceStableNull C hα R ≤ LinearMap.ker (fullSourceRow C hα (δ.val.comp X.tests.classOf)) := by
  intro f hf
  exact (Submodule.mem_dualAnnihilator _).mp δ.property _ hf

end Langlands.Stabilization.Ordinary.Spectral
