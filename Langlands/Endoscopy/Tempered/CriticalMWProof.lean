import Langlands.Endoscopy.Tempered.CriticalMWStatement
import Langlands.Stabilization.Global.HeckeSplitProof
import Langlands.Stabilization.Global.HeckeJointProof
import Langlands.Stabilization.Global.HeckeOrdinaryProof
import Langlands.Stabilization.Global.HeckeDiscreteProof
import Langlands.Stabilization.StandardModel.TwistedBalanceProof
import Langlands.Stabilization.StandardModel.TwistedSigmaProof
import Langlands.Stabilization.StandardModel.FibreComparisonProof
import Langlands.Stabilization.StandardModel.LevelComparisonProof
import Langlands.Stabilization.StandardModel.LevelSumsProof
import Langlands.Stabilization.StandardModel.WeylRegroupingProof
import Langlands.Stabilization.StandardModel.EndoscopicRegroupingProof
import Langlands.Endoscopy.Tempered.CriticalTwistProof

/-! # A critical comparison from the adelic formula -/

noncomputable section
set_option autoImplicit false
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

set_option maxHeartbeats 3600000 in
theorem criticalMW :
    CriticalMWStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁} := by
  intro hmw hd hc hr hl h P E assembled deg Z _ _ D K ram Idx θ S Idx₀ Δ O B₀ P₀
    N d U W hi sep O₀ param H φ t c L
  have trace := (U.from_formula hmw hd hr hl W hi sep).1
  have coeff := trace.2.2.1
  have hp := trace.2.2.2.2.2.1
  obtain ⟨A₀⟩ := trace.2.2.2.2.2.2.2.2
  obtain ⟨Y₀, atParam⟩ := U.at_parameters hc hr hl hp A₀ param
  have nonsimple : 1 < φ.val.val.card := by
    change 1 < E.setting.seed.card
    rw [E.seed]
    obtain ⟨j, hj⟩ := E.L.repeated
    exact lt_of_lt_of_le (by rwa [assembled.mult]) (Multiset.count_le_card (E.simple.entry j) _)
  refine ⟨nonsimple, trace, A₀, Y₀, atParam, ?_⟩
  intro sites J
  constructor
  · intro e
    let A := B₀.globalData e.val
    have hw := coeff.2 e.val
    exact ⟨⟨A.elliptic, (B₀.datum e.val).isCocycle, A.projection, A.continuous, A.dense,
      A.G, A.H, A.pull, A.twist, A.θ, A.descends, A.semisimple⟩, rfl, HEq.rfl, HEq.rfl,
      hw.2.2.2.2.trans (congrArg (fun z : ℚ => (z : ℂ)) hw.2.1)⟩
  intro e R₀ _ ξ ψ trivialOn square red conn
  let laws := HeckeCanonical.laws.{r₁,u₁,v₁,w₁}
  have level := levelComparison.{p₁,p₂,p₃,0,0,0,0,V₁,B,0}
  have geo := criticalTwist twistedBalance twistedSigma fibreComparison heckeSplit laws.fixed
    heckeJoint heckeOrdinary laws.levels heckeDiscrete level levelSums weylRegrouping
    endoscopicRegrouping h E assembled deg J e ξ trivialOn square red conn
  refine ⟨geo.2.1, ?_⟩
  intro T Y M₀ sign regular elliptic
  suffices ∃ X : TwistedBalance.Expansion J φ M₀ Y₀.W h T,
      X.scale = (1 / 2 : ℂ) * ((Y.sign : ℤ) : ℂ) ∧ X.value = Y.value from
    ⟨this, twistedBalance twistedSigma fibreComparison h J φ M₀ Y₀.W ψ T square geo.1 red conn
      Y₀.comparison this.choose⟩
  refine (level levelSums weylRegrouping endoscopicRegrouping).2 L J φ M₀ Y₀.W h T Y
    ?_ elliptic
  intro f
  obtain ⟨V, good, off, fV, a, hf, nonzero, onDisplay⟩ :=
    ((regular f).and_eventually (atParam.tests f)).exists
  obtain ⟨blocks, regroup⟩ := good off fV a hf nonzero
  have proper := (onDisplay φ).2 blocks nonsimple.ne'
  exact ⟨V, fV, joint U.chart N a, hf, proper.1, proper.2.1, regroup⟩

end Langlands.Endoscopy.Tempered
