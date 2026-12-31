import Langlands.Endoscopy.Tempered.CriticalParametersStatement
import Langlands.Endoscopy.Tempered.CriticalUnitaryLabelsProof
import Langlands.Endoscopy.Tempered.CriticalMainBlockProof

/-! # From individual eigenforms to the parameter input of the comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6800
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization Langlands.Stabilization.Global HeckeSpectrum Spectral
open Spectral.AdelicTwist.Stability HeckeOrigin HeckeRealization
open HeckeDiagram.Twisted.ComparisonData

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe r₁ u₁ v₁ w₁

/-- The image of the chosen eigenform determines the same block sum on
every larger level for the constituent. This works before specialization
at any parameter or use of a spectral comparison. -/
theorem parameters_of_forms
    {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    {Φ : HeckeParameter X E C n}
    (H : HeckeFormImage.Inputs Φ S N d O) (hr : ram ⊆ X.V) (hR : Φ.Rigid)
    (hc : ∀ᶠ p in cofinite, ∀ hp : p ∉ X.U.bad, Nonempty (HeckeFrobeniusBlocks.Cycles Φ hp))
    (ht : ∀ᶠ p in cofinite, ∀ hp : p ∉ X.U.bad, Nonempty (HeckeDualBlocks.Chart Φ hp)) :
    ParameterData Φ S N d O := by
  refine ⟨?_, hR, (HeckeDualBlocks.formula Φ ht).duality, HeckeFrobeniusBlocks.separates hc,
    ⟨H.ident, fun i hi => ⟨H.size i hi, ?_⟩⟩, ?_⟩
  · intro i hi
    obtain ⟨_, a, _, he, s, hs, -⟩ := H.block i hi
    refine ⟨s, fun V hv c b hb he' => ?_⟩
    exact hs.congr (HeckeFormImage.agrees (H.forms i hi) (a := a) (b := b) he (hr.trans hv) hb he')
  · intro V hv c b hb he ψ hψ
    obtain ⟨s, hs, hw⟩ := H.fits hi (hr.trans hv) hb he
    exact hw ψ (hR V b _ s ((Φ.fits_family ψ).congr hψ) hs)
  · intro i hi
    obtain ⟨Y, Z, h, M, _⟩ := H.realized hi
    exact ⟨Y, Z, h, ⟨M⟩⟩

theorem criticalParameters :
    CriticalParametersStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      r₁,u₁,v₁,w₁} := by
  intro P E assembled deg Z _ _ D K ram Idx θ S Idx₀ Δ O B₀ P₀ N d U O₀ L recov H hc ht
  obtain ⟨polys, _, rigid⟩ := criticalUnitaryLabels L
  have hR := rigid recov
  refine ⟨parameters_of_forms H U.aligned.ramified hR hc ht, ?_⟩
  intro hg χ hχ hstd V δ
  exact criticalMainBlock E assembled deg D _
    (criticalSatake_of_positive hg hstd (polys χ hχ)) hR V (joint U.chart N δ)

end Langlands.Endoscopy.Tempered
