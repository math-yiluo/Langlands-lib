import Langlands.Stabilization.StandardModel.SiteDetection
import Langlands.Stabilization.Global.HeckeDeterminant

/-! # Exclusion from transfer and detection at a simple site -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Tempered
open Langlands.Stabilization
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Filter Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization.StandardModel SiteDetection HeckeDiagram WeakGlobalization
universe B r₁ u₁ v₁ w₁ i w v
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-- Undetected sites require no lower data. At a site excluded from
transfer of the parameter, detection is equivalent to a nonzero prediction. -/
def CriticalExclusionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n)
    (M : ∀ j : Z.simple, (Z.family Φ h Y.W').system.Test j.val →ₗ[ℂ] ℂ)
    {I₀ : Type i} [Fintype I₀] {W : Type w} [Group W] [TopologicalSpace W]
    {L : LocalData I₀ W} {Ω : Type v} [AddCommGroup Ω]
    (χ : SiteParity.Data C Z.simple Ω) (A₀ : L.Simple C) (j : Z.simple),
    (¬ Detected Y Q h φ M j → Sources Y Q h φ M χ A₀ j) ∧
    ((Z.family Φ h Y.W').Excluded φ j → (Detected Y Q h φ M j ↔ M j ≠ 0))

end Langlands.Endoscopy.Tempered
