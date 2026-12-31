import Langlands.Stabilization.Ordinary.Spectral.SourceStableSupport

/-! # Free height cuts on a restricted local test space -/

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

/-- A cover descends to a subspace containing the space being covered.
Only components used by the cover need to be kept. -/
theorem ComponentCover.restrict {E : Type*} [AddCommGroup E] [Module ℂ E]
    {K J U : Submodule ℂ E} {par : Set (Submodule ℂ E)}
    {par' : Set (Submodule ℂ U)} (h : ComponentCover K J par) (hj : J ≤ U)
    (hp : ∀ A ∈ par, A ≤ J → A.comap U.subtype ∈ par') :
    ComponentCover (E := ↥U) (K.comap U.subtype) (J.comap U.subtype) par' := by
  let L := J.comap U.subtype ⊓ K.comap U.subtype ⊔
    ⨆ A ∈ par', ⨆ (_ : A ≤ J.comap U.subtype), A
  have h' : J ≤ L.map U.subtype := by
    refine le_trans h (sup_le ?_ (iSup_le fun A => iSup_le fun ha => iSup_le fun hA => ?_))
    · intro x hx
      exact ⟨⟨x, hj hx.1⟩, Submodule.mem_sup_left hx, rfl⟩
    · intro x hx
      refine ⟨⟨x, hj (hA hx)⟩, Submodule.mem_sup_right ?_, rfl⟩
      have hle : A.comap U.subtype ≤ ⨆ B ∈ par', ⨆ (_ : B ≤ J.comap U.subtype), B :=
        le_iSup_of_le _ (le_iSup_of_le (hp A ha hA)
          (le_iSup_of_le (Submodule.comap_mono hA) le_rfl))
      exact hle (show (⟨x, hj (hA hx)⟩ : U) ∈ A.comap U.subtype from hx)
  intro x hx
  obtain ⟨y, hy, he⟩ := h' (show x.val ∈ J from hx)
  rw [← show y = x from Subtype.ext he]
  exact hy

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (H : SourceHeight X) (R : StableSource X)
  {Idx : Type*} {Y : Idx → Type} (φ : ∀ i, Y i → Distribution (rationalPoints X.G))
  (s : Set Idx) (a : SourceFreeHeight C)

local instance sourceSupportedGroup : AddCommGroup (sourceSupported C hα φ s) :=
  Submodule.addCommGroup (R := ℂ) (M := ↥C.compactTests) (sourceSupported C hα φ s)

/-- A height window viewed inside the space with allowed labels `s`. -/
abbrev sourcePart (t : Set Idx) :=
  (sourceWindow C hα a φ t).comap (sourceSupported C hα φ s).subtype

/-- The parabolic components used within `s`, already cut to a free height. -/
def sourceParabolic (P : Set Idx) : Set (Submodule ℂ (sourceSupported C hα φ s)) :=
  {U | ∃ b, ∃ i ∈ s ∩ P, U = sourcePart C hα φ s b {i}}

/-- Removing redundant support conditions identifies this space with the
original window. -/
def sourcePartEquiv {t : Set Idx} (ht : t ⊆ s) :
    sourcePart C hα φ s a t ≃ₗ[ℂ] sourceWindow C hα a φ t where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, sourceWindow_le_supported ht x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Ordinary orbital integrals restricted to the allowed labels. -/
def sourcePartRow (p : SourceFibreIndex C a) (r : (R.classes p.val).reps) :
    sourceSupported C hα φ s →ₗ[ℂ] ℂ :=
  (sourceFibreRow C H R a p r).comp (sourceSupported C hα φ s).subtype

variable {C R φ} {t : Set Idx}

theorem SourceStableSpectrum.part_null (B : SourceStableSpectrum R φ t) :
    MinimalProducts.nullPiece (E := ↥(sourceSupported C hα φ s)) (sourcePart C hα φ s a s)
      (Set.range fun p => ∑ r, sourcePartRow C hα H R φ s a p r) =
    sourcePart C hα φ s a (s ∩ t) := by
  unfold sourcePart
  rw [← B.nullPiece C hα H]
  ext f
  simp only [MinimalProducts.nullPiece, Submodule.mem_comap, Submodule.mem_inf,
    Submodule.mem_iInf, Set.forall_mem_range, LinearMap.mem_ker, LinearMap.sum_apply,
    sourcePartRow, LinearMap.comp_apply, Submodule.subtype_apply]

namespace SourceTori

variable {I : Idx → Type} [∀ i, Fintype (I i)]
  {ψ : ∀ i, (I i → ℂˣ) → Distribution (rationalPoints X.G)} {d : ∀ i, I i → SourceFreeHeight C}
  {W : Idx → Type} [∀ i, Group (W i)] [∀ i, MulAction (W i) (I i → ℂˣ)] [∀ i, Fintype (W i)]
  {P : Set Idx} (A : SourceTori.{v} C ψ d W P)

/-- Free height projection within the restricted space. -/
def supportCut : Module.End ℂ (sourceSupported C hα ψ s) :=
  ((sourceFreeCut C hα a).comp (sourceSupported C hα ψ s).subtype).codRestrict _ fun f =>
    (sourceFreeCut_mem C hα a _ (A.stable s) f.property).2

theorem supportCut_mem (f : sourceSupported C hα ψ s) :
    A.supportCut hα s a f ∈ sourcePart C hα ψ s a s :=
  sourceFreeCut_mem C hα a _ (A.stable s) f.property

theorem supportCut_finite (f : sourceSupported C hα ψ s) :
    ∃ u : Finset (SourceFreeHeight C), ∀ w, u ⊆ w → ∑ b ∈ w, A.supportCut hα s b f = f := by
  refine ⟨(finite_sourceFreeClasses C f.val).toFinset, fun w hw => ?_⟩
  apply (sourceSupported C hα ψ s).subtype_injective
  rw [map_sum]
  exact sourceFreeCut_sum C hα f.val (fun _ hx => hw ((finite_sourceFreeClasses C f.val).mem_toFinset.mpr hx))

theorem supportCut_row (p : SourceFibreIndex C a) (r : (R.classes p.val).reps)
    (f : sourceSupported C hα ψ s) :
    sourcePartRow C hα H R ψ s a p r (A.supportCut hα s a f) = sourcePartRow C hα H R ψ s a p r f :=
  sourceFibreRow_freeCut C hα H R a p r f.val

variable {K : Submodule ℂ ↥C.compactTests}

include A in
theorem partCover (ht : t ⊆ s) (he : sourceWindow C hα a ψ (s \ P) ≤ K) :
    ComponentCover (E := ↥(sourceSupported C hα ψ s)) (K.comap (sourceSupported C hα ψ s).subtype)
      (sourcePart C hα ψ s a t) (sourceParabolic C hα ψ s P) := by
  let par : Set (Submodule ℂ ↥C.compactTests) := {U | ∃ i ∈ t ∩ P, U = sourceWindow C hα a ψ {i}}
  have hsub : t \ P ⊆ s \ P := fun _ hi => ⟨ht hi.1, hi.2⟩
  have h : ComponentCover (E := ↥C.compactTests) K (sourceWindow C hα a ψ t) par :=
    (A.partition hα t a).cover ((sourceWindow_mono hsub).trans he)
      fun i hi => ⟨i, hi, rfl⟩
  refine h.restrict (sourceWindow_le_supported ht) ?_
  rintro _ ⟨i, hi, rfl⟩ _
  exact ⟨a, i, ⟨ht hi.1, hi.2⟩, rfl⟩

include A in
theorem partNullCover (B : SourceStableSpectrum R ψ t) (he : sourceWindow C hα a ψ (s \ P) ≤ K) :
    ComponentCover (E := ↥(sourceSupported C hα ψ s)) (K.comap (sourceSupported C hα ψ s).subtype)
      (MinimalProducts.nullPiece (E := ↥(sourceSupported C hα ψ s)) (sourcePart C hα ψ s a s)
        (Set.range fun p => ∑ r, sourcePartRow C hα H R ψ s a p r)) (sourceParabolic C hα ψ s P) := by
  rw [B.part_null hα H s a]
  exact A.partCover hα s a Set.inter_subset_left he

end SourceTori
end Langlands.Stabilization.Ordinary.Spectral
