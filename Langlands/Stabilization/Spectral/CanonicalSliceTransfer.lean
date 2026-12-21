import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.Geometry.Manifold.LinearLieGroup.FiniteDimensionalUnitHomSmooth
import Langlands.Global.AdelicSubgroupUnimodularityProof
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Returning the split central character to the test -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.SelectedFourier

namespace Langlands.Stabilization.Spectral

universe u z

/-- The label on the canonical space corresponding to `s` on the action twisted by `χ`.
The trivial character leaves both components unchanged. -/
def canonicalLabel {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} (χ : AdelicGroupPoints F G →* Circle)
    (hc : Continuous χ) (s : Label F G hsmooth) : Label F G hsmooth := by
  classical
  let _ := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let _ := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let _ := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
  let _ : LieGroup I (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G) :=
    LieGroup.of_le (n := ∞) (by simp)
  let incl := (ofInfinite F G).toMonoidHom
  have hsm : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (χ (incl x) : ℂ)) := by
    let ψ := Circle.toUnits.comp (χ.comp incl)
    have hψ : Continuous ψ := by
      apply Units.isEmbedding_val₀.continuous_iff.mpr
      exact continuous_subtype_val.comp (hc.comp (ofInfinite F G).continuous)
    have h := LinearLieGroup.finiteDimensionalUnitHomSmooth
      (InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G)
      ℂ Measure.haar ψ hψ
    exact Units.contMDiff_val.comp h
  let ℓ := twistDifferential I χ incl
  have hℓ := twistDifferential_lie I (χ := χ) («ι» := incl) hsm
  exact if χ = 1 then s else
    ⟨s.ν.comp (centerShift (-ℓ) (neg_lie_eq_zero hℓ)), fun g => (χ g : ℂ)⁻¹ * s.c g⟩

/-- Separation on the normalized action transfers to the canonical action with the
split character in the integrated test and the inverse translation on the labels. -/
def CanonicalSliceTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hsmooth : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (B : Datum hG A) (s : Label F G hsmooth)
    (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
    (V : Finset (Langlands.Global.FinitePlace F))
    (_ : IsCompact (CanonicalSelectedTrace.outside (G := G) L V : Set (AdelicGroupPoints F G)))
    (m : Measure (AdelicGroupPoints F G)) [SFinite m]
    (hm : ∀ x, AEStronglyMeasurable (fun g => B.action g x) m)
    {J : Type z} (test : J → AdelicGroupPoints F G → ℂ)
    (hf : ∀ t, Integrable (test t) m) (I R : J → ℂ),
    let r := canonicalLabel B.ξ B.continuous_ξ s
    (B.ξ = 1 → r = s) ∧
    (DiscreteTermSeparation I R (fun t => integratedOperator m B.norm_action hm (test t) (hf t))
      B.U (s.parts L V B.action B.norm_action) →
    DiscreteTermSeparation I R
      (fun t => integratedOperator m (norm_canonicalL2RightAction hG)
        (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable)
        (shift B.ξ 1 (test t))
        (integrable_shift 1 (continuous_subtype_val.comp B.continuous_ξ).aestronglyMeasurable (hf t)))
      B.U (levelSelectedParts hG hsmooth r.ν L V r.c))

end Langlands.Stabilization.Spectral
