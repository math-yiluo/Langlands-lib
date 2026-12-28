import Langlands.Endoscopy.Tempered.CriticalTraceStatement
import Langlands.Endoscopy.Tempered.CriticalSitesProof
import Langlands.Endoscopy.Tempered.CriticalMWProof
import Langlands.Endoscopy.Tempered.CriticalProperProof

/-! # Simultaneous specialization of the three comparisons -/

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
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram CriticalBalance
open Langlands.CompactIwasawa
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
universe b₁ z₂

open CriticalTrace

theorem criticalTrace :
    CriticalTraceStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂} := by
  intro hmw hd hc hr hl hi hs ha h P E assembled deg Z _ _ D K ram Idx θ S Idx₀ Δ O B₀ P₀
    N d U W hind sep O₀ param H φ
  obtain ⟨_, _, A₀, Y₀, hA, atSites⟩ :=
    criticalMW.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁} hmw hd hc hr hl h E assembled deg D P₀ U W hind sep O₀ param
  refine ⟨A₀, Y₀, hA, ?_⟩
  intro sites J R₁ Q ho hK hm e R₀ _ ξ M₀ geom
  let _ := sites.affine
  let _ := sites.finiteType
  obtain ⟨adm, sym, cen, ⟨res, bounds⟩, cov, lifts, weights⟩ :=
    criticalSites.{r₁,u₁,v₁,w₁,B,b₁,z₂} hi U Y₀ Q ho hK hm
  obtain ⟨triv, sq, red, conn, T, Y, regular, elliptic⟩ := geom
  have bal := ((atSites sites).2 e ξ triv sq red conn).2 T Y M₀ regular elliptic
  have proper := criticalProper.{r₁,u₁,v₁,w₁,B,V₁,p₁,p₂,p₃} hr hl Y₀ Q U.ordinary φ M₀
  refine ⟨adm, sym, cen, ⟨res, bounds _ _⟩, fun j => cov j _ _, ?_, ?_, bal.2, ?_, ?_⟩
  · rintro j ⟨model, inf, fin⟩
    exact (lifts j model inf fin).1
  · rintro j ⟨⟨Ac, simple⟩, outer⟩
    exact (weights j Ac simple).2 outer
  · intro S ho j hj
    exact (proper j).1.mpr (ho j hj)
  · intro j Ac R _ ψ p L simple ids regroup
    obtain ⟨fibres, descends, groups⟩ := regroup
    exact ((proper j).2 hs ha h Ac L fibres ids (weights j Ac simple).1 groups).2 descends

end Langlands.Endoscopy.Tempered
