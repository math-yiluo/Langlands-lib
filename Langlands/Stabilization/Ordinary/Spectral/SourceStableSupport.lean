import Langlands.Stabilization.Ordinary.Spectral.SourceFibreRows
import Langlands.Stabilization.Ordinary.Spectral.SourceTori

/-! # Stable spectral support of compact source tests -/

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

section Pointwise

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Pointwise closure of a span of distributions in the space of all functions. -/
def pointwiseSpan (S : Set (E →ₗ[ℂ] ℂ)) : Set (E → ℂ) :=
  closure ((fun U : E →ₗ[ℂ] ℂ => ⇑U) '' (Submodule.span ℂ S : Set (E →ₗ[ℂ] ℂ)))

theorem pointwiseSpan_zero {S : Set (E →ₗ[ℂ] ℂ)} {u : E → ℂ} (hu : u ∈ pointwiseSpan S)
    {f : E} (h : ∀ U ∈ S, U f = 0) : u f = 0 := by
  have hc : IsClosed {v : E → ℂ | v f = 0} := isClosed_eq (continuous_apply f) continuous_const
  refine closure_minimal ?_ hc hu
  rintro _ ⟨U, hU, rfl⟩
  change U f = 0
  induction hU using Submodule.span_induction with
  | mem U hU => exact h U hU
  | zero => rfl
  | add U V _ _ hU hV => rw [LinearMap.add_apply, hU, hV, add_zero]
  | smul c U _ hU => rw [LinearMap.smul_apply, hU, smul_zero]

end Pointwise

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G) (H : SourceHeight X) (R : StableSource X)
  {Idx : Type*} {Y : Idx → Type} (φ : ∀ i, Y i → Distribution (rationalPoints X.G))
  (t : Set Idx)

/-- The components outside `t` consist of stable rows and their span approximates
all regular stable orbital evaluations on ordinary Schwartz–Bruhat tests. -/
structure SourceStableSpectrum : Prop where
  stable : ∀ i ∉ t, ∀ y, ∃ δ : stableDual X.tests (sourceRows X R),
    φ i y = δ.val.comp X.tests.classOf
  dense : ∀ p, (fun g => stableRow X.tests (sourceRows X R) p (X.tests.classOf g)) ∈
    pointwiseSpan (offComponents φ t)

variable {R φ t} (B : SourceStableSpectrum R φ t)

namespace SourceStableSpectrum

include B

theorem support : sourceStableNull C hα R = sourceSupported C hα φ t := by
  apply le_antisymm
  · intro f hf
    refine mem_sourceSupported.mpr fun i hi y => ?_
    obtain ⟨δ, hδ⟩ := B.stable i hi y
    rw [hδ]
    exact fullSourceRow_stable C hα R δ hf
  · intro f hf
    change X.tests.classOf (sourceRepresentativeTest C hα f) ∈ stableKernel X.tests (sourceRows X R)
    rw [stableKernel, Submodule.mem_iInf]
    intro p
    refine pointwiseSpan_zero (B.dense p) (f := sourceRepresentativeTest C hα f) ?_
    rintro _ ⟨i, hi, y, rfl⟩
    exact (mem_sourceSupported.mp hf) i hi y

theorem nullPiece (a : SourceFreeHeight C) (s : Set Idx) :
    MinimalProducts.nullPiece (E := ↥C.compactTests) (sourceWindow C hα a φ s)
      (Set.range fun p => ∑ r, sourceFibreRow C H R a p r) =
    sourceWindow C hα a φ (s ∩ t) := by
  rw [nullPiece_sourceWindow, B.support C hα, sourceWindow_inter]
  ext f
  simp only [Submodule.mem_inf, mem_sourceWindow, mem_sourceSupported]
  exact ⟨fun h => ⟨h.1, h.1.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem zero_on_component {i : Idx} (hi : i ∉ t) {f : C.compactTests}
    (hf : f ∈ sourceStableNull C hα R) (y : Y i) : fullSourceRow C hα (φ i y) f = 0 :=
  (mem_sourceSupported.mp (B.support C hα ▸ hf)) i hi y

end SourceStableSpectrum

variable {C} {I : Idx → Type} [∀ i, Fintype (I i)]
  {ψ : ∀ i, (I i → ℂˣ) → Distribution (rationalPoints X.G)} {d : ∀ i, I i → SourceFreeHeight C}
  {W : Idx → Type} [∀ i, Group (W i)] [∀ i, MulAction (W i) (I i → ℂˣ)] [∀ i, Fintype (W i)]
  {P : Set Idx}

/-- The cover for sums of rational orbital evaluations on a single free height. -/
theorem SourceTori.nullCover (A : SourceTori.{v} C ψ d W P) (B' : SourceStableSpectrum R ψ t)
    (a : SourceFreeHeight C) (s : Set Idx)
    {K : Submodule ℂ ↥C.compactTests} {par : Set (Submodule ℂ ↥C.compactTests)}
    (he : sourceWindow C hα a ψ ((s ∩ t) \ P) ≤ K)
    (hp : ∀ i ∈ (s ∩ t) ∩ P, sourceWindow C hα a ψ {i} ∈ par) :
    ComponentCover (E := ↥C.compactTests) K
      (MinimalProducts.nullPiece (E := ↥C.compactTests) (sourceWindow C hα a ψ s)
        (Set.range fun p => ∑ r, sourceFibreRow C H R a p r)) par := by
  rw [B'.nullPiece C hα H]
  exact (A.partition hα (s ∩ t) a).cover he hp

end Langlands.Stabilization.Ordinary.Spectral
