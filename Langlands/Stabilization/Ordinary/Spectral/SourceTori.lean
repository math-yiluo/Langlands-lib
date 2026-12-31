import Langlands.Stabilization.Ordinary.Spectral.SourceLevel
import Langlands.Stabilization.Ordinary.Spectral.SourceCosetImage
import Langlands.Stabilization.Ordinary.Spectral.SourceLaurentSpectrum

/-! # Spectral support for a family of complex tori -/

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
  (hα : X.α = Iso.refl X.G)
  {R : Type*} {Y : R → Type}

/-- Spectral support without a height condition. -/
abbrev sourceSupported (φ : ∀ i, Y i → Distribution (rationalPoints X.G)) (s : Set R) :=
  sourceSpectralTests C (fullSourceRow C hα '' offComponents φ s)

variable {C hα} {φ : ∀ i, Y i → Distribution (rationalPoints X.G)} {s t : Set R}

theorem mem_sourceSupported {f : C.compactTests} :
    f ∈ sourceSupported C hα φ s ↔ ∀ i ∉ s, ∀ y, fullSourceRow C hα (φ i y) f = 0 := by
  rw [sourceSupported, mem_sourceSpectralTests]
  constructor
  · exact fun hf i hi y => hf _ ⟨φ i y, ⟨i, hi, y, rfl⟩, rfl⟩
  · rintro hf _ ⟨_, ⟨i, hi, y, rfl⟩, rfl⟩
    exact hf i hi y

theorem sourceSupported_univ : sourceSupported C hα φ Set.univ = ⊤ := by
  apply top_unique
  intro f _
  exact mem_sourceSupported.mpr fun _ hi => (hi (Set.mem_univ _)).elim

theorem sourceSupported_inter : sourceSupported C hα φ (s ∩ t) =
    sourceSupported C hα φ s ⊓ sourceSupported C hα φ t := by
  ext f
  simp only [Submodule.mem_inf, mem_sourceSupported]
  constructor
  · exact fun h => ⟨fun i hi => h i (fun hit => hi hit.1), fun i hi => h i (fun his => hi his.2)⟩
  · rintro ⟨hs, ht⟩ i hi
    by_cases h : i ∈ s
    · exact ht i (fun ht' => hi ⟨h, ht'⟩)
    · exact hs i h

theorem sourceWindow_le_supported {a : SourceFreeHeight C} (hst : s ⊆ t) :
    sourceWindow C hα a φ s ≤ sourceSupported C hα φ t :=
  fun _ hf => (sourceWindow_mono hst hf).2

variable {I : R → Type} [∀ i, Fintype (I i)]
  (ψ : ∀ i, (I i → ℂˣ) → Distribution (rationalPoints X.G))
  (d : ∀ i, I i → SourceFreeHeight C)

/-- Spectral coordinates for the individual components. Only indices in `P`
need the double-coset calculation, lifting and finiteness at each level. -/
structure SourceTori (C : SourceCentre X) {I : R → Type} [∀ i, Fintype (I i)]
    (ψ : ∀ i, (I i → ℂˣ) → Distribution (rationalPoints X.G)) (d : ∀ i, I i → SourceFreeHeight C)
    (W : R → Type) [∀ i, Group (W i)] [∀ i, MulAction (W i) (I i → ℂˣ)] [∀ i, Fintype (W i)]
    (P : Set R) : Prop where
  character : ∀ i y, ∃ ω, ψ i y ∈ sourceCharacterSpan.{v} C ω
  twist : ∀ i l y, ψ i (Torus.twist (d i) l y) = sourceExpTwist C l (ψ i y)
  cosets : ∀ i ∈ P, SourceCosetImage (offComponents ψ {i}) (ψ i) (W i)
  level : SourceLevelFinite.{v} C ψ P

namespace SourceTori

variable {ψ d} {W : R → Type} [∀ i, Group (W i)] [∀ i, MulAction (W i) (I i → ℂˣ)]
  [∀ i, Fintype (W i)] {P : Set R} (A : SourceTori.{v} C ψ d W P)

include A

theorem stable (s : Set R) (l : SourceFreeHeight C →+ ℝ) :
    ∀ U ∈ offComponents ψ s, sourceExpTwist C l U ∈ Submodule.span ℂ (offComponents ψ s) := by
  rintro _ ⟨i, hi, y, rfl⟩
  exact Submodule.subset_span ⟨i, hi, _, A.twist i l y⟩

theorem outside (s : Set R) : ∀ U ∈ offComponents ψ s, ∃ ω, U ∈ sourceCharacterSpan.{v} C ω := by
  rintro _ ⟨i, _, y, rfl⟩
  exact A.character i y

variable (hα : X.α = Iso.refl X.G)

theorem image {i : R} (hi : i ∈ P) :
    SourcePaleyWiener C hα (offComponents ψ {i}) (ψ i) (Torus.laurentAlgebra (I i)) (W i) :=
  (A.cosets i hi).image C hα (A.outside {i}) (A.character i)

theorem family {i : R} (hi : i ∈ P)
    (hr : Module.finrank ℤ (SourceFreeHeight C) < Fintype.card (I i))
    (ha : Torus.AffineAction (W i) (I i))
    (hc : ∀ (w : W i) l y, w • Torus.twist (d i) l y = Torus.twist (d i) l (w • y)) :
    SourceLaurentFamily.{v} C hα (offComponents ψ {i}) (ψ i) (d i) (W i) :=
  ⟨hr, ha, hc, A.stable {i}, A.twist i, A.image hα hi, A.outside {i},
    fun t => A.character i (Torus.unitaryPoint t)⟩

theorem partition (s : Set R) (a : SourceFreeHeight C) : SourcePartition C hα a ψ s P where
  finite f _ := A.level.active hα s f
  lift i hi f hf := (A.image hα hi.2).localize (Torus.twist (d i)) (A.stable {i}) (A.twist i) f hf.1
    ((A.cosets i hi.2).forward (sourceRepresentativeTest C hα f))

/-- Keep the remainder in the target and split the rest into individual
parabolic components at individual free heights. -/
theorem cover {K : Submodule ℂ ↥C.compactTests} {par : Set (Submodule ℂ ↥C.compactTests)}
    (he : ∀ a, sourceWindow C hα a ψ (s \ P) ≤ K)
    (hp : ∀ a, ∀ i ∈ s ∩ P, sourceWindow C hα a ψ {i} ∈ par) :
    ComponentCover (E := ↥C.compactTests) K (sourceSupported C hα ψ s) par := by
  have hh : sourceSupported C hα ψ s = ⨆ a, sourceWindow C hα a ψ s :=
    sourceSpectralTests_eq_iSup_free C hα _ (A.stable s)
  refine le_trans (le_of_eq hh) (iSup_le fun a => ?_)
  refine le_trans (le_of_eq (A.partition hα s a).split) (sup_le ?_ (iSup_le fun i => iSup_le fun hi => ?_))
  · exact le_sup_of_le_left (le_inf (sourceWindow_le_supported Set.sdiff_subset) (he a))
  · have hm : sourceWindow C hα a ψ {i} ≤ sourceSupported C hα ψ s :=
      sourceWindow_le_supported (Set.singleton_subset_iff.mpr hi.1)
    exact le_sup_of_le_right (le_iSup_of_le _ (le_iSup_of_le (hp a i hi) (le_iSup_of_le hm le_rfl)))

end SourceTori
end Langlands.Stabilization.Ordinary.Spectral
