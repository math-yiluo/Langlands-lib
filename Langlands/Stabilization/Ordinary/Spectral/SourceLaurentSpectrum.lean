import Langlands.Stabilization.Ordinary.Spectral.SourceFreeMultiplier
import Langlands.Stabilization.Ordinary.Spectral.LaurentTorus

/-! # Removing the double vanishing condition on a Laurent component -/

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
  (outside : Set (Distribution (rationalPoints X.G))) {I : Type} [Fintype I]
  (φ : (I → ℂˣ) → Distribution (rationalPoints X.G))
  (d : I → SourceFreeHeight C)

/-- A component with a complex torus of spectral parameters. The
Paley–Wiener hypothesis is imposed before cutting at a height. -/
structure SourceLaurentFamily (W : Type) [Group W] [MulAction W (I → ℂˣ)] : Prop where
  rank : Module.finrank ℤ (SourceFreeHeight C) < Fintype.card I
  affine : Torus.AffineAction W I
  commute : ∀ (w : W) l y, w • Torus.twist d l y = Torus.twist d l (w • y)
  stable : ∀ l, ∀ U ∈ outside, sourceExpTwist C l U ∈ Submodule.span ℂ outside
  twist : ∀ l y, φ (Torus.twist d l y) = sourceExpTwist C l (φ y)
  image : SourcePaleyWiener C hα outside φ (Torus.laurentAlgebra I) W
  outer : ∀ U ∈ outside, ∃ ω, U ∈ sourceCharacterSpan.{v} C ω
  inner : ∀ t, ∃ ω, φ (Torus.unitaryPoint t) ∈ sourceCharacterSpan.{v} C ω

namespace SourceLaurentFamily

variable {C hα outside φ d} {W : Type} [Group W] [MulAction W (I → ℂˣ)]
  (h : SourceLaurentFamily.{v} C hα outside φ d W)

include h in
theorem finite_series (a : SourceFreeHeight C) (f : sourceFreeComponent C hα a outside) :
    Torus.IsCharacterSum (fun t => fullSourceRow C hα (φ (Torus.unitaryPoint t)) f.val) := by
  have hp : sourceFreeTransform C hα a outside φ f ∈ Torus.laurentAlgebra I :=
    ((h.image _).mp ⟨f.val, f.property.2, fun _ => rfl⟩).1
  exact Torus.characterSum_of_laurent hp

variable [Fintype W] {meas : ∀ z : centralPoints X.G, Measures X z}
  {J : Type} {b : Module.Basis J ℂ (sourceOver X {1})}
  {dt : Measure (I → Circle)} [dt.IsHaarMeasure] [dt.InnerRegular]

include h in
theorem orbitalSpectrum (H : SourceHeight X) (par : Set J) (a : SourceFreeHeight C)
    (hd : ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
        dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ) (sourceOrbitForm C meas b z j) ρ) :
    OrbitalSpectrum (E := ↥C.compactTests)
      (C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par))
      (sourceFreeComponent C hα a outside) (sourceFreeTransform C hα a outside φ) := by
  have hexp := sourceFreeExpansion_of_distributions C hα a outside φ Torus.unitaryPoint dt meas b
    h.outer h.inner (h.finite_series a) hd
  have := sourceHeightQuotient_finite_type C
  obtain ⟨m, hm, ht⟩ := Torus.exists_relative_monomial d h.rank
  refine hexp.orbitalSpectrum H hα par (Torus.monomial m)
    (sourceRelativeAlgebra C (Torus.twist d) (Torus.laurentAlgebra I))
    (h.affine.affineCharacters hm) ?_ ?_ (h.image.multiply a (Torus.twist d) h.stable h.twist)
  · refine fun w => ⟨h.affine.mem m w, fun l y => ?_⟩
    dsimp only
    rw [h.commute, ht]
  · refine fun w => ⟨h.affine.inv_mem m w, fun l y => ?_⟩
    dsimp only
    rw [h.commute, ht]

include h in
/-- The samples of the discrete form may vary with the height. -/
theorem remove (H : SourceHeight X) (par : Set J)
    (hd : ∀ a, ∀ q : sourceCentralFibre C a, ∃ z : centralPoints X.G, sourceHeightClass C z.val = q.val ∧
      ∀ j, ∃ ρ, ComponentDensity (E := ↥C.compactTests) (sourceFreeComponent C hα a outside)
        dt Torus.unitaryPoint (sourceFreeTransform C hα a outside φ) (sourceOrbitForm C meas b z j) ρ)
    {L : C.compactTests →ₗ[ℂ] ℂ}
    (hl : ∀ a, ∃ s : Finset (I → ℂˣ), ∀ f : sourceFreeComponent C hα a outside,
      (∀ y ∈ s, fullSourceRow C hα (φ y) f.val = 0) → L f.val = 0)
    (h₀ : sourceSpectralTests C (fullSourceRow C hα '' outside) ⊓
      C.doubleZeroTests (TranslatedUnipotent.ofBasis meas H hα b par) ≤ LinearMap.ker L) :
    sourceSpectralTests C (fullSourceRow C hα '' outside) ≤ LinearMap.ker L := by
  rw [sourceSpectralTests_eq_iSup_free C hα outside h.stable]
  refine iSup_le fun a => ?_
  have hs := h.orbitalSpectrum H par a (hd a)
  exact (OrbitalSpectrum.localSpectrum (E := ↥C.compactTests) hs (L := L) (hl a)).remove
    (le_trans (inf_le_inf (fun _ hf => hf.2) le_rfl) h₀)

end SourceLaurentFamily
end Langlands.Stabilization.Ordinary.Spectral
