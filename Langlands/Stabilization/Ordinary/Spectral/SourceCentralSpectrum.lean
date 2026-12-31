import Langlands.Stabilization.Ordinary.Spectral.SourceRestricted

/-! # Stable spectral detection with a fixed central character -/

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

attribute [local instance] sourceSupportedGroup

/-- Approximation by functionals remains valid after restriction along a linear map. -/
theorem pointwiseSpan_comp {E V : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (p : V →ₗ[ℂ] E) {S : Set (E →ₗ[ℂ] ℂ)} {u : E → ℂ} (hu : u ∈ pointwiseSpan S) :
    (u ∘ p) ∈ pointwiseSpan (p.dualMap '' S) := by
  let F : (E → ℂ) → (V → ℂ) := fun g => g ∘ p
  have hc : Continuous F := continuous_pi fun x => continuous_apply (p x)
  have hm : Submodule.span ℂ S ≤ (Submodule.span ℂ (p.dualMap '' S)).comap p.dualMap :=
    Submodule.span_le.mpr fun U hU => Submodule.subset_span ⟨U, hU, rfl⟩
  have hcl : IsClosed (F ⁻¹' pointwiseSpan (p.dualMap '' S)) := isClosed_closure.preimage hc
  refine closure_minimal ?_ hcl hu
  rintro _ ⟨U, hU, rfl⟩
  exact subset_closure ⟨p.dualMap U, hm hU, rfl⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (H : SourceHeight X) (R : StableSource X)
  {Idx : Type*} {Y : Idx → Type} (φ : ∀ i, Y i → Distribution (rationalPoints X.G))
  (t : Set Idx)

/-- Stability and density are imposed only on the compact tests for `C`.
The stable spectral labels form the complement of `t`. -/
structure SourceCentralSpectrum : Prop where
  stable : ∀ i ∉ t, ∀ y, ∃ δ : stableDual X.tests (sourceRows X R),
    fullSourceRow C hα (φ i y) = fullSourceRow C hα (δ.val.comp X.tests.classOf)
  dense : ∀ p, (fun f => stableRow X.tests (sourceRows X R) p
    (X.tests.classOf (sourceRepresentativeTest C hα f))) ∈
    pointwiseSpan (fullSourceRow C hα '' offComponents φ t)

variable {R φ t}

theorem SourceStableSpectrum.central (B : SourceStableSpectrum R φ t) :
    SourceCentralSpectrum C hα R φ t where
  stable i hi y := by
    obtain ⟨δ, he⟩ := B.stable i hi y
    exact ⟨δ, congrArg (fullSourceRow C hα) he⟩
  dense p := by
    have hp := pointwiseSpan_comp (E := SchwartzBruhat (rationalPoints X.G))
      (V := ↥C.compactTests) (S := offComponents φ t)
      (u := fun g => stableRow X.tests (sourceRows X R) p (X.tests.classOf g))
      (sourceRepresentativeTest C hα) (B.dense p)
    exact hp

variable {C hα} (B : SourceCentralSpectrum C hα R φ t)

namespace SourceCentralSpectrum

include B

theorem support : sourceStableNull C hα R = sourceSupported C hα φ t := by
  refine le_antisymm (fun f hf => mem_sourceSupported.mpr fun i hi y => ?_) ?_
  · obtain ⟨δ, he⟩ := B.stable i hi y
    rw [he]
    exact fullSourceRow_stable C hα R δ hf
  · intro f hf
    change X.tests.classOf (sourceRepresentativeTest C hα f) ∈ stableKernel X.tests (sourceRows X R)
    rw [stableKernel, Submodule.mem_iInf]
    intro p
    exact pointwiseSpan_zero (B.dense p) (f := f) ((mem_sourceSpectralTests C).mp hf)

theorem part_null (s : Set Idx) (a : SourceFreeHeight C) :
    MinimalProducts.nullPiece (E := ↥(sourceSupported C hα φ s)) (sourcePart C hα φ s a s)
      (Set.range fun p => ∑ r, sourcePartRow C hα H R φ s a p r) =
    sourcePart C hα φ s a (s ∩ t) := by
  have he : MinimalProducts.nullPiece (E := ↥C.compactTests) (sourceWindow C hα a φ s)
      (Set.range fun p => ∑ r, sourceFibreRow C H R a p r) = sourceWindow C hα a φ (s ∩ t) := by
    rw [nullPiece_sourceWindow, B.support, sourceWindow_inter]
    ext f
    simp only [Submodule.mem_inf, mem_sourceWindow, mem_sourceSupported]
    exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  unfold sourcePart
  rw [← he]
  ext f
  simp only [MinimalProducts.nullPiece, Submodule.mem_comap, Submodule.mem_inf,
    Submodule.mem_iInf, Set.forall_mem_range, LinearMap.mem_ker, LinearMap.sum_apply,
    sourcePartRow, LinearMap.comp_apply, Submodule.subtype_apply]

end SourceCentralSpectrum

variable {I : Idx → Type} [∀ i, Fintype (I i)]
  {ψ : ∀ i, (I i → ℂˣ) → Distribution (rationalPoints X.G)} {d : ∀ i, I i → SourceFreeHeight C}
  {W : Idx → Type} [∀ i, Group (W i)] [∀ i, MulAction (W i) (I i → ℂˣ)] [∀ i, Fintype (W i)]
  {P : Set Idx}

theorem SourceTori.centralNullCover (A : SourceTori.{v} C ψ d W P)
    (B' : SourceCentralSpectrum C hα R ψ t) (s : Set Idx) (a : SourceFreeHeight C)
    {K : Submodule ℂ ↥C.compactTests} (he : sourceWindow C hα a ψ (s \ P) ≤ K) :
    ComponentCover (E := ↥(sourceSupported C hα ψ s)) (K.comap (sourceSupported C hα ψ s).subtype)
      (MinimalProducts.nullPiece (E := ↥(sourceSupported C hα ψ s)) (sourcePart C hα ψ s a s)
        (Set.range fun p => ∑ r, sourcePartRow C hα H R ψ s a p r)) (sourceParabolic C hα ψ s P) := by
  rw [B'.part_null H s a]
  exact A.partCover hα s a Set.inter_subset_left he

end Langlands.Stabilization.Ordinary.Spectral
