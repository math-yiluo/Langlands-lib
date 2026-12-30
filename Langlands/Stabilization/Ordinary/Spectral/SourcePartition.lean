import Langlands.Stabilization.Ordinary.Spectral.SourceFreeMultiplier

/-! # Separating the parabolic part of the spectral support on a free height -/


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

variable {Idx : Type*} {Y : Idx → Type}

/-- Rows lying on a component outside a given set of components. -/
def offComponents {E : Type*} (φ : ∀ i, Y i → E) (s : Set Idx) : Set E :=
  {u | ∃ i ∉ s, ∃ y, φ i y = u}

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (a : SourceFreeHeight C)
  (φ : ∀ i, Y i → Distribution (rationalPoints X.G))

/-- Tests at height `a` supported spectrally on `s`. -/
abbrev sourceWindow (s : Set Idx) := sourceFreeComponent C hα a (offComponents φ s)

variable {C hα a φ} {s t P : Set Idx}

theorem mem_sourceWindow {f : C.compactTests} :
    f ∈ sourceWindow C hα a φ s ↔ (∀ x, sourceFreeClass C x ≠ a → f.val.val x = 0) ∧
      ∀ i ∉ s, ∀ y, fullSourceRow C hα (φ i y) f = 0 := by
  constructor
  · intro hf
    exact ⟨hf.1, fun i hi y => (mem_sourceSpectralTests C).mp hf.2 _
      ⟨φ i y, ⟨i, hi, y, rfl⟩, rfl⟩⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, (mem_sourceSpectralTests C).mpr ?_⟩
    rintro _ ⟨_, ⟨i, hi, y, rfl⟩, rfl⟩
    exact h i hi y

theorem sourceWindow_mono (hst : s ⊆ t) : sourceWindow C hα a φ s ≤ sourceWindow C hα a φ t := by
  intro f hf
  obtain ⟨h₁, h₂⟩ := mem_sourceWindow.mp hf
  exact mem_sourceWindow.mpr ⟨h₁, fun i hi => h₂ i (fun h => hi (hst h))⟩

theorem sourceWindow_inter : sourceWindow C hα a φ (s ∩ t) =
    sourceWindow C hα a φ s ⊓ sourceWindow C hα a φ t := by
  refine le_antisymm (le_inf (sourceWindow_mono Set.inter_subset_left)
    (sourceWindow_mono Set.inter_subset_right)) ?_
  intro f hf
  refine mem_sourceWindow.mpr ⟨hf.1.1, fun i hi => ?_⟩
  by_cases h : i ∈ s
  · exact (mem_sourceWindow.mp hf.2).2 i (fun h' => hi ⟨h, h'⟩)
  · exact (mem_sourceWindow.mp hf.1).2 i h

/-- The image theorem on a single component and the forward transform law
on all tests suffice to isolate that component without changing height. -/
theorem SourcePaleyWiener.localize {i : Idx} {W : Type} [Group W] [MulAction W (Y i)]
    {B : Subalgebra ℂ (Y i → ℂ)}
    (h : SourcePaleyWiener C hα (offComponents φ {i}) (φ i) B W)
    (u : (SourceFreeHeight C →+ ℝ) → Y i → Y i)
    (ho : ∀ l, ∀ U ∈ offComponents φ {i}, sourceExpTwist C l U ∈ Submodule.span ℂ (offComponents φ {i}))
    (ht : ∀ l y, φ i (u l y) = sourceExpTwist C l (φ i y))
    (f : C.compactTests) (hf : ∀ x, sourceFreeClass C x ≠ a → f.val.val x = 0)
    (hφ : (fun y => fullSourceRow C hα (φ i y) f) ∈ B ∧
      ∀ (w : W) y, fullSourceRow C hα (φ i (w • y)) f = fullSourceRow C hα (φ i y) f) :
    ∃ g ∈ sourceWindow C hα a φ {i}, ∀ y, fullSourceRow C hα (φ i y) g = fullSourceRow C hα (φ i y) f := by
  have he (l : SourceFreeHeight C →+ ℝ) (y : Y i) : fullSourceRow C hα (φ i (u l y)) f =
      (Circle.exp (l a) : ℂ) * fullSourceRow C hα (φ i y) f := by
    rw [ht]
    exact fullSourceRow_exp_of_support C hα a _ l f hf
  obtain ⟨g, hg⟩ := (h.free_image a u ho ht (fun y => fullSourceRow C hα (φ i y) f)).mpr ⟨hφ, he⟩
  exact ⟨g.val, g.property, congrFun hg⟩

/-- Finiteness and individual localization only on the parabolic indices
in the allowed support. -/
structure SourcePartition (C : SourceCentre X) (hα : X.α = Iso.refl X.G) (a : SourceFreeHeight C)
    (φ : ∀ i, Y i → Distribution (rationalPoints X.G)) (s P : Set Idx) : Prop where
  finite : ∀ f ∈ sourceWindow C hα a φ s,
    {i | i ∈ s ∩ P ∧ ∃ y, fullSourceRow C hα (φ i y) f ≠ 0}.Finite
  lift : ∀ i ∈ s ∩ P, ∀ f ∈ sourceWindow C hα a φ s,
    ∃ g ∈ sourceWindow C hα a φ {i}, ∀ y, fullSourceRow C hα (φ i y) g = fullSourceRow C hα (φ i y) f

namespace SourcePartition

variable (h : SourcePartition C hα a φ s P)

include h in
theorem split : sourceWindow C hα a φ s = sourceWindow C hα a φ (s \ P) ⊔
    ⨆ i ∈ s ∩ P, sourceWindow C hα a φ {i} := by
  classical
  refine le_antisymm ?_ (sup_le (sourceWindow_mono Set.sdiff_subset)
    (iSup_le fun i => iSup_le fun hi => sourceWindow_mono (Set.singleton_subset_iff.mpr hi.1)))
  intro f hf
  let r := (h.finite f hf).toFinset
  have hr (i : Idx) : i ∈ r ↔ i ∈ s ∩ P ∧ ∃ y, fullSourceRow C hα (φ i y) f ≠ 0 :=
    (h.finite f hf).mem_toFinset
  have hex (i : Idx) : ∃ g ∈ sourceWindow C hα a φ {i}, i ∈ r → ∀ y,
      fullSourceRow C hα (φ i y) g = fullSourceRow C hα (φ i y) f := by
    by_cases hi : i ∈ r
    · obtain ⟨g, hg, he⟩ := h.lift i ((hr i).mp hi).1 f hf
      exact ⟨g, hg, fun _ => he⟩
    · exact ⟨0, Submodule.zero_mem _, fun hi' => (hi hi').elim⟩
  choose g hg he using hex
  have hu : ∑ i ∈ r, g i ∈ sourceWindow C hα a φ s := by
    exact Submodule.sum_mem _ fun i hi => sourceWindow_mono
      (Set.singleton_subset_iff.mpr ((hr i).mp hi).1.1) (hg i)
  refine Submodule.mem_sup.mpr ⟨f - ∑ i ∈ r, g i, ?_, ∑ i ∈ r, g i,
    Submodule.sum_mem _ (fun i hi => Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem ((hr i).mp hi).1 (hg i))), sub_add_cancel f (∑ i ∈ r, g i)⟩
  have hd := Submodule.sub_mem (M := ↥C.compactTests) (sourceWindow C hα a φ s) hf hu
  refine mem_sourceWindow.mpr ⟨hd.1, fun i hi y => ?_⟩
  by_cases his : i ∈ s
  · have hip : i ∈ P := Classical.byContradiction fun hh => hi ⟨his, hh⟩
    erw [map_sub (fullSourceRow C hα (φ i y)) f (∑ j ∈ r, g j)]
    rw [map_sum, sub_eq_zero]
    have hz (j : Idx) (hj : j ≠ i) : fullSourceRow C hα (φ i y) (g j) = 0 :=
      (mem_sourceWindow.mp (hg j)).2 i (Ne.symm hj) y
    by_cases hir : i ∈ r
    · rw [Finset.sum_eq_single_of_mem i hir (fun j _ hj => hz j hj), he i hir]
    · rw [Finset.sum_eq_zero (fun j hj => hz j (fun hji => hir (hji ▸ hj)))]
      exact Classical.byContradiction fun hn => hir ((hr i).mpr ⟨⟨his, hip⟩, y, hn⟩)
  · exact (mem_sourceWindow.mp hd).2 i his y

include h in
theorem cover {K : Submodule ℂ ↥C.compactTests} {par : Set (Submodule ℂ ↥C.compactTests)}
    (hK : sourceWindow C hα a φ (s \ P) ≤ K)
    (hp : ∀ i ∈ s ∩ P, sourceWindow C hα a φ {i} ∈ par) :
    ComponentCover (E := ↥C.compactTests) K (sourceWindow C hα a φ s) par := by
  refine le_trans (le_of_eq h.split) (sup_le (le_sup_of_le_left (le_inf
    (sourceWindow_mono Set.sdiff_subset) hK)) (iSup_le fun i => iSup_le fun hi => ?_))
  have hi' : sourceWindow C hα a φ {i} ≤ sourceWindow C hα a φ s :=
    sourceWindow_mono (Set.singleton_subset_iff.mpr hi.1)
  exact le_sup_of_le_right (le_iSup_of_le _ (le_iSup_of_le (hp i hi) (le_iSup_of_le hi' le_rfl)))

end SourcePartition
end Langlands.Stabilization.Ordinary.Spectral
