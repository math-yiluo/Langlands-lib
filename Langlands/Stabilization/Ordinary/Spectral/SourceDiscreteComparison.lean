import Langlands.Stabilization.Ordinary.Spectral.SourceLaurentSpectrum
import Langlands.Stabilization.Ordinary.Spectral.SourceTwistSamples
import Langlands.Stabilization.Ordinary.Spectral.LaurentDescent

/-! # Discrete comparisons on a parabolic source component -/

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
  (P : Parameters.{w,u,z} A) {Λ : Type v}
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  (hα : X.α = Iso.refl X.G)
  (outside : Set (Distribution (rationalPoints X.G))) {I : Type} [Fintype I]
  (φ : (I → ℂˣ) → Distribution (rationalPoints X.G))

/-- Families of global tests parametrized by the local source. Proper
transfers admit lifts on the entire family. Labelled ordinary characters
have local distribution expansions with bounded numbers of twist orbits. -/
structure SourceDescent (ω : Λ)
    (Good : ∀ i, (P.Ω i → Λ) → ℝ → (C.compactTests → (A.site i).Test) → Prop) : Prop where
  profiles : ∀ i p t g, Good i p t g → ∀ j, ((A.site i).data.component j).FiniteProfiles t
  expansion : ∀ i p t g, Good i p t g → ∃ n, ∀ π : (A.site i).data.Support t,
    label (fun j => p ∘ P.coord i j) π = ω → ∃ U, SourceTwistExpansion C outside φ n U ∧
      ∀ f, character (A.site i).data ((A.site i).data.tag π) (g f) = fullSourceRow C hα U f
  places : ∀ i p t g, Good i p t g → A.CommonPlaces i g
  lower : ∀ i p t g, Good i p t g → P.SliceNull i p ω t
  lift : ∀ i p t g, Good i p t g → ∀ c, (∃ f, c ∈ A.active i (g f)) →
    ∃ b : C.compactTests → (A.site (A.next i c)).Test,
      (∀ f, (A.link i c).levels.kernel.mkQ (b f) = (A.link i c).valid.transferMap (g f)) ∧
      Good (A.next i c) (p ∘ P.push i c) (t + (A.link i c).shift) b

namespace SourceDescent

variable {P C hα outside φ} {ω : Λ}
  {Good : ∀ i, (P.Ω i → Λ) → ℝ → (C.compactTests → (A.site i).Test) → Prop}
  {W : Type} [Group W] [MulAction W (I → ℂˣ)] {d : I → SourceFreeHeight C}

/-- Restrict every family in the descent to one free height. -/
theorem sampled (h : P.SourceDescent C hα outside φ ω Good)
    (hs : SourceLaurentFamily.{r} C hα outside φ d W) (a : SourceFreeHeight C)
    {i : Idx} {p : P.Ω i → Λ} {t : ℝ} {g : C.compactTests → (A.site i).Test}
    (hg : Good i p t g) :
    P.Sampled (sourceFreeTransform C hα a outside φ) ω i p t (fun f => g f.val) := by
  let E := sourceFreeComponent C hα a outside
  let R (j : Idx) (q : P.Ω j → Λ) (s : ℝ) (b : E → (A.site j).Test) :=
    ∃ u, Good j q s u ∧ b = fun f => u f.val
  have hl : P.LaurentDescent (sourceFreeTransform C hα a outside φ) ω R := by
    constructor
    · rintro j q s _ ⟨u, hu, rfl⟩
      exact h.profiles j q s u hu
    · rintro j q s _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn⟩ := h.expansion j q s u hu
      refine ⟨n, fun π hπ => ?_⟩
      obtain ⟨U, hU, he⟩ := hn π hπ
      simp only [he]
      exact SourceTwistExpansion.evaluationSum C hα outside a hU
    · rintro j q s _ ⟨u, hu, rfl⟩
      obtain ⟨V, hV, hd, he⟩ := h.places j q s u hu
      exact ⟨V, hV, hd, fun f => he f.val⟩
    · rintro j q s _ ⟨u, hu, rfl⟩
      exact h.lower j q s u hu
    · rintro j q s _ ⟨u, hu, rfl⟩ c ⟨f, hf⟩
      obtain ⟨b, hb, hb'⟩ := h.lift j q s u hu c ⟨f.val, hf⟩
      exact ⟨fun x => b x.val, fun x => hb x.val, b, hb', rfl⟩
  refine hl.sampled (fun f => ?_) ⟨g, hg, rfl⟩
  exact ((hs.image _).mp ⟨f.val, f.property.2, fun _ => rfl⟩).1

variable {i : Idx} {ν : P.Ω i} {t : ℝ} {M : (A.site i).data.Level}
  {B : C.compactTests →ₗ[ℂ] M.Tests}
  {L : ∀ j, (P.Ω j → P.Ω i) → ℝ → (C.compactTests → (A.site j).Test) → Prop}
  (h : P.SourceDescent C hα outside φ ν L) (hs : SourceLaurentFamily.{r} C hα outside φ d W)
  (hb : L i id t (fun f => extend M (B f)))

include h hs hb in
theorem comparisons (a : SourceFreeHeight C) :
    ∃ s : Finset (I → ℂˣ), ∀ f : sourceFreeComponent C hα a outside,
      (∀ y ∈ s, fullSourceRow C hα (φ y) f.val = 0) →
        P.differenceForm i t M ν (B f.val) = 0 ∧
        ∀ hq, P.stableForm i hq t M ν (B f.val) = 0 := by
  have hg := h.sampled hs a (i := i) (p := id) (t := t)
    (g := fun f => extend M (B f)) hb
  exact Sampled.comparisons (P := P) (i := i) (ω₀ := ν) (t := t) (M := M)
    (φ := ⇑(sourceFreeTransform C hα a outside φ))
    (b := fun f : sourceFreeComponent C hα a outside => B f.val) hg

variable [Fintype W] {meas : ∀ z : centralPoints X.G, Measures X z}
  {J : Type} {b : Module.Basis J ℂ (sourceOver X {1})}
  {dt : Measure (I → Circle)} [dt.IsHaarMeasure] [dt.InnerRegular]

include h hs hb in
/-- The restricted identity implies the full component identity for the
difference of the endoscopic and ordinary discrete slices at this level. -/
theorem remove_difference (H : SourceHeight X) (par : Set J)
    (hd : ∀ a, ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
        dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ) (sourceOrbitForm C meas b z j) ρ)
    (h₀ : ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside),
      f ∈ C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par) →
      P.differenceForm i t M ν (B f) = 0) :
    ∀ f ∈ sourceSpectralTests C (fullSourceRow C hα '' outside),
      P.differenceForm i t M ν (B f) = 0 := by
  refine fun f hf => hs.remove H par hd (L := (P.differenceForm i t M ν).comp B) ?_
    (fun g hg => h₀ g hg.1 hg.2) hf
  intro a
  obtain ⟨s, he⟩ := h.comparisons hs hb a
  exact ⟨s, fun g hg => (he g hg).1⟩

end SourceDescent
end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
