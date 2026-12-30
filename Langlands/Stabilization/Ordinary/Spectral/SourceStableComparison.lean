import Langlands.Stabilization.Ordinary.Spectral.SourceDiscreteComparison
import Langlands.Stabilization.Ordinary.Spectral.SourcePartition
import Langlands.Stabilization.Ordinary.Spectral.SourceSpectralPiece

/-! # Removing unipotent restrictions on a union of spectral components -/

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

open Langlands.Global Langlands.Endoscopy.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open CentralTranslation AdelicDiscrete DiscretePowers
universe w u v z r

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom

variable {K : Type} [Field K] [NumberField K] {Idx : Type u} {A : Diagram.{w,u} K Idx}
  (P : Parameters.{w,u,z} A)
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)
  (outside : Set (Distribution (rationalPoints X.G)))
  {i : Idx} (ν : P.Ω i) (t : ℝ) {M : (A.site i).data.Level} (B : C.compactTests →ₗ[ℂ] M.Tests)
  (meas : ∀ z : centralPoints X.G, Measures X z) {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))

/-- Local data on a parabolic component for a fixed global family. We ask
for Fourier pieces in one orbital basis, and allow another basis in the
hypothesis of the removal theorem. -/
def SourceComparison : Prop :=
  ∃ (I : Type) (_ : Fintype I) (φ : (I → ℂˣ) → Distribution (rationalPoints X.G))
    (d : I → SourceFreeHeight C) (W : Type) (_ : Group W) (_ : Fintype W)
    (_ : MulAction W (I → ℂˣ)) (dt : Measure (I → Circle)), dt.IsHaarMeasure ∧ dt.InnerRegular ∧
    SourceLaurentFamily.{r} C hα outside φ d W ∧
    (∃ L : ∀ j, (P.Ω j → P.Ω i) → ℝ → (C.compactTests → (A.site j).Test) → Prop,
      P.SourceDescent C hα outside φ ν L ∧ L i id t (fun f => extend M (B f))) ∧
    ∀ a, ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
      ∀ j, (sourceOrbitForm C meas b z j).comp (sourceFreeComponent C hα a outside).subtype ∈
        Submodule.span ℂ (sourceSpectralPieces C hα outside φ dt a)

variable {P C hα outside ν t B meas b} {J' : Type}
  (H : SourceHeight X) (b' : Module.Basis J' ℂ (sourceOver X {1})) (par : Set J')

/-- The finite sampling is simultaneous for the difference and quasisplit
residual forms. Thus the same proof works for every form in their span. -/
theorem SourceComparison.remove (h : P.SourceComparison.{w,u,z,r} C hα outside ν t B meas b)
    {L : M.Tests →ₗ[ℂ] ℂ}
    (hl : L ∈ Submodule.span ℂ (insert (P.differenceForm i t M ν)
      (Set.range fun hq => P.stableForm i hq t M ν)))
    (h₀ : ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside),
      f ∈ C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b' par) → L (B f) = 0) :
    ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside), L (B f) = 0 := by
  obtain ⟨I, _, φ, d, W, _, _, _, dt, _, _, hs, ⟨D, hD, hb⟩, hd⟩ := h
  refine fun f hf => hs.remove (dt := dt) H par (b := b') (meas := meas) ?_
    (L := L.comp B) ?_ (fun g hg => h₀ g hg.1 hg.2) hf
  · intro a q
    obtain ⟨z, hz, ho⟩ := hd a q
    exact ⟨z, hz, hs.density_of_basis H b' ho⟩
  · intro a
    obtain ⟨s, he⟩ := hD.comparisons hs hb a
    refine ⟨s, fun g hg => ?_⟩
    have hk : Submodule.span ℂ (insert (P.differenceForm i t M ν)
        (Set.range fun hq => P.stableForm i hq t M ν)) ≤
        LinearMap.ker (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (B g.val)) := by
      apply Submodule.span_le.mpr
      rintro _ (rfl | ⟨hq, rfl⟩)
      · exact (he g hg).1
      · exact (he g hg).2 hq
    exact hk hl

theorem SourceComparison.remove_stable (h : P.SourceComparison.{w,u,z,r} C hα outside ν t B meas b)
    (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit)
    (h₀ : ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside),
      f ∈ C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b' par) →
      P.stableForm i hq t M ν (B f) = 0) :
    ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside), P.stableForm i hq t M ν (B f) = 0 :=
  h.remove H b' par (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨hq, rfl⟩)) h₀

/-- At one place the other factors stay fixed. The family of parabolic
charts can vary over the allowed indices. -/
theorem remove_on_source_support {R : Type*} {Y : R → Type}
    {φ : ∀ k, Y k → Distribution (rationalPoints X.G)} {s Q : Set R}
    (ho : ∀ l, ∀ U ∈ offComponents φ s, sourceExpTwist C l U ∈ Submodule.span ℂ (offComponents φ s))
    (hp : ∀ a, SourcePartition C hα a φ s Q)
    (he : ∀ a, sourceWindow C hα a φ (s \ Q) ≤
      C.zeroTests (TranslatedUnipotent.ofBasis meas H hα b' par))
    (hc : ∀ k ∈ s ∩ Q, P.SourceComparison.{w,u,z,r} C hα (offComponents φ {k}) ν t B meas b)
    {L : M.Tests →ₗ[ℂ] ℂ}
    (hl : L ∈ Submodule.span ℂ (insert (P.differenceForm i t M ν)
      (Set.range fun hq => P.stableForm i hq t M ν)))
    (h₀ : ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' offComponents φ s),
      f ∈ C.zeroTests (TranslatedUnipotent.ofBasis meas H hα b' par) → L (B f) = 0) :
    ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' offComponents φ s), L (B f) = 0 := by
  suffices hh : sourceSpectralTests C (fullSourceRow C hα '' offComponents φ s) ≤
      LinearMap.ker (L.comp B) from fun f hf => hh hf
  rw [sourceSpectralTests_eq_iSup_free C hα _ ho]
  refine iSup_le fun a => ?_
  change sourceWindow C hα a φ s ≤ _
  rw [(hp a).split]
  refine sup_le (fun f hf => h₀ f (sourceWindow_mono Set.sdiff_subset hf).2 (he a hf))
    (iSup_le fun k => iSup_le fun hk => ?_)
  intro f hf
  refine (hc k hk).remove H b' par hl ?_ f hf.2
  intro g hg hg₀
  refine h₀ g ((mem_sourceSpectralTests C).mpr ?_) (C.doubleZeroTests_le _ hg₀)
  rintro _ ⟨_, ⟨j, hj, y, rfl⟩, rfl⟩
  exact (mem_sourceSpectralTests C).mp hg _ ⟨_, ⟨j, fun hjk => hj
    (Set.singleton_subset_iff.mpr hk.1 hjk), y, rfl⟩, rfl⟩

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
