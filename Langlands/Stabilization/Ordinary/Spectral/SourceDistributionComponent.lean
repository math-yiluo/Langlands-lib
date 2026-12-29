import Langlands.Stabilization.Ordinary.Spectral.SourceFullTrace
import Langlands.Representation.Smooth.Schur.Proof

/-! # Spectral components defined by local character distributions -/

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
universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (q : SourceHeightQuotient C)

/-- Virtual character distributions with specified period and central kernel actions. -/
def sourceCharacterSpan (ω : centralPoints X.G → ℂ) :
    Submodule ℂ (Distribution (rationalPoints X.G)) :=
  Submodule.span ℂ {U | ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V)
    (π : Representation ℂ (rationalPoints X.G) V) (hπ : IsAdmissible π),
      (∀ z : C.Z, ∀ v, π z.val v = (C.ζ z : ℂ) • v) ∧
      (∀ k ∈ (sourceCentralChart X).kernel, ∀ v, π k.val⁻¹ v = ω k • v) ∧
      U = Character.distribution X.D.dg π hπ}

theorem irreducible_mem_sourceCharacterSpan {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (rationalPoints X.G) V) (hπ : IsAdmissible π)
    (hi : π.IsIrreducible) (hζ : ∀ z : C.Z, ∀ v, π z.val v = (C.ζ z : ℂ) • v) :
    ∃ ω, Character.distribution X.D.dg π hπ ∈ sourceCharacterSpan.{v} C ω := by
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter π hπ hi
  let i : centralPoints X.G → Subgroup.center (rationalPoints X.G) :=
    fun k => ⟨k.val, (rationalCenterComparison F X.G X.D.reductive).le k.property⟩
  exact ⟨fun k => χ (i k)⁻¹, Submodule.subset_span
    ⟨V, _, _, π, hπ, hζ, fun k _ => hχ (i k)⁻¹, rfl⟩⟩

theorem sourceCharacterSpan_slice {ω : centralPoints X.G → ℂ}
    {U : Distribution (rationalPoints X.G)} (hu : U ∈ sourceCharacterSpan.{v} C ω) :
    (sourceClassSlice C hα q).dualMap U ∈ sourceTraceSpan.{v} C hα q ω := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨V, _, _, π, hπ, hζ, ha, rfl⟩ := h
    exact Submodule.subset_span ⟨V, _, _, π, hπ, hζ, ha, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

variable (outside : Set (Distribution (rationalPoints X.G)))

/-- Tests supported on `q` with all outside distributions zero on their representative slice. -/
abbrev sourceDistributionComponent : Submodule ℂ C.compactTests :=
  sourceTraceComponent C q ((sourceClassSlice C hα q).dualMap '' outside)

theorem fullSourceRow_of_support (U : Distribution (rationalPoints X.G)) (f : C.compactTests)
    (hf : ∀ x, sourceHeightClass C x ≠ q → f.val.val x = 0) :
    fullSourceRow C hα U f = U (sourceClassSlice C hα q f) := by
  have he : sourceHeightCut C hα q f = f := by
    refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    rw [sourceHeightCut_apply]
    split
    · rfl
    · exact (hf _ ‹_›).symm
  have h := DFunLike.congr_fun (fullSourceRow_cut C hα U q) f
  rwa [LinearMap.comp_apply, he, LinearMap.comp_apply] at h

theorem sourceTraceComponent_full :
    sourceTraceComponent C q (fullSourceRow C hα '' outside) =
      sourceDistributionComponent C hα q outside := by
  ext f
  constructor
  · rintro ⟨hf, ho⟩
    refine ⟨hf, ?_⟩
    rintro _ ⟨U, hu, rfl⟩
    exact (fullSourceRow_of_support C hα q U f hf).symm.trans (ho _ ⟨U, hu, rfl⟩)
  · rintro ⟨hf, ho⟩
    refine ⟨hf, ?_⟩
    rintro _ ⟨U, hu, rfl⟩
    exact (fullSourceRow_of_support C hα q U f hf).trans (ho _ ⟨U, hu, rfl⟩)

theorem sourceSpectralTests_eq_iSup_distributions
    (hs : ∀ ψ : Multiplicative (SourceHeightQuotient C) →* Circle, ∀ U ∈ outside,
      sourceDistributionTwist C (Circle.toUnits.comp ψ) U ∈ Submodule.span ℂ outside) :
    sourceSpectralTests C (fullSourceRow C hα '' outside) =
      ⨆ r, sourceDistributionComponent C hα r outside := by
  rw [sourceSpectralTests_eq_iSup_of_twist C hα (sourceTwistStable_image C hα outside hs)]
  exact iSup_congr fun r => sourceTraceComponent_full C hα r outside

variable {T Y : Type} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [PreconnectedSpace T]
  (φ : Y → Distribution (rationalPoints X.G)) (e : T → Y)

/-- Evaluation of local distributions on a single-class component. -/
abbrev sourceDistributionTransform : sourceDistributionComponent C hα q outside →ₗ[ℂ] Y → ℂ :=
  sourceTraceTransform C q (fun y => (sourceClassSlice C hα q).dualMap (φ y))
    ((sourceClassSlice C hα q).dualMap '' outside)

theorem sourceDistributionTransform_apply (f : sourceDistributionComponent C hα q outside) (y : Y) :
    sourceDistributionTransform C hα q outside φ f y = fullSourceRow C hα (φ y) f.val :=
  (fullSourceRow_of_support C hα q (φ y) f.val f.property.1).symm

theorem sourceOrbitExpansion_of_distributions [MeasurableSpace T] (dt : Measure T)
    (meas : ∀ z : centralPoints X.G, Measures X z)
    {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))
    (ho : ∀ U ∈ outside, ∃ ω, U ∈ sourceCharacterSpan.{v} C ω)
    (hi : ∀ t, ∃ ω, φ (e t) ∈ sourceCharacterSpan.{v} C ω)
    (hp : ∀ f : sourceDistributionComponent C hα q outside,
      Torus.IsCharacterSum (fun t => fullSourceRow C hα (φ (e t)) f.val))
    (hd : (∃ z : centralPoints X.G, sourceHeightClass C z.val = q) →
      ∃ z : centralPoints X.G, sourceHeightClass C z.val = q ∧
        ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceDistributionComponent C hα q outside)
          dt e (sourceDistributionTransform C hα q outside φ) (sourceOrbitForm C meas b z j) ρ) :
    SourceOrbitExpansion C meas b (sourceCentralChart X) q dt e
      (sourceDistributionTransform C hα q outside φ) := by
  refine sourceOrbitExpansion_of_traces.{v} C hα q _ e dt meas b ?_ ?_ ?_ hd
  · rintro _ ⟨U, hu, rfl⟩
    obtain ⟨ω, hω⟩ := ho U hu
    exact ⟨ω, sourceCharacterSpan_slice C hα q hω⟩
  · intro t
    obtain ⟨ω, hω⟩ := hi t
    exact ⟨ω, sourceCharacterSpan_slice C hα q hω⟩
  · intro f
    have he := hp f
    simp_rw [fullSourceRow_of_support C hα q _ f.val f.property.1] at he
    exact he

end Langlands.Stabilization.Ordinary.Spectral
