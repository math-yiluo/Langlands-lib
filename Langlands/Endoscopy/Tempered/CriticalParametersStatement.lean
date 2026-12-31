import Langlands.Endoscopy.Tempered.CriticalUnitaryLabelsStatement
import Langlands.Stabilization.Global.HeckeFormImage
import Langlands.Stabilization.Global.HeckeDualBlocks

/-! # Parameter data and the discrete summand at a critical row -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 6800
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open LevelComparison

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁
open Filter HeckeOrigin Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Spectral.AdelicTwist.Stability
open Spectral.Theorem HeckeRealization
universe q₁ t₁ z₁
open Langlands.Automorphic.DiscreteHeckeIsolation

/-- Obtain the parameter inputs from one form per contributing representation.
The main-term calculation uses the additional canonical string hypotheses. -/
def CriticalParametersStatement : Prop :=
  ∀
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N)
    {K : AdelicLevels E.setting.K Z.G} {ram : Finset (FinitePlace E.setting.K)} {Idx : Type w₁}
    {θ : AdelicTwist E.setting.K Z.G} {S : AdelicSpectrum.{v₁,w₁} θ K ram Idx}
    {Idx₀ : Type u₁} {Δ : Diagram.{r₁,u₁} E.setting.K Idx₀} {O : HeckeDiagram Δ}
    {B₀ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} (P₀ : O.Twisted B₀)
    {N : AdelicSpectralNorms θ} {d : Idx → ℂ} (U : P₀.ComparisonData N d)
    (O₀ : AutomorphicModel Z.D),
    UnitaryLabels D → Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryAt.{0,0}
      E.setting.E →
    HeckeFormImage.Inputs D S N d O₀ →
    (∀ᶠ p in cofinite, ∀ hp : p ∉ Z.U.bad, Nonempty (HeckeFrobeniusBlocks.Cycles D hp)) →
    (∀ᶠ p in cofinite, ∀ hp : p ∉ Z.U.bad, Nonempty (HeckeDualBlocks.Chart D hp)) →
    HeckeDiagram.Twisted.ComparisonData.ParameterData D S N d O₀ ∧
    (GeneralLinearCuspidalDatumGramClassStatement →
    ∀ (χ : HeckeCharacter E.setting.E), (∀ x, ‖(χ x : ℂ)‖ = 1) →
    (∀ (r : ℕ) (h : E.setting.N = r + 1),
      StandardCharts (levi U.chart U.model U.reference) (h ▸ D.std) χ.finiteUniformizerValue) →
    ∀ (V : Finset (FinitePlace E.setting.K)) (δ : Display (X := Z) S d V),
    let H := levi U.chart U.model U.reference
    let J := joint U.chart N δ
    let φ := E.linear assembled deg
    H.DiscreteBlocks D J ∧
      (∀ a : J.pairs, classOf (J.family a) = D.c φ →
        (J.label a).parts Z.U.K V H.B.action H.B.norm_action = ∅) ∧
      ∀ (t : ℝ) (f : Z.Level V), (∑' a : J.fibre (id ∘ classOf) t (D.c φ), H.main J f a.val) = 0)

end Langlands.Endoscopy.Tempered
