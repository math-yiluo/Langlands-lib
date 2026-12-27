import Langlands.Endoscopy.Tempered.CriticalOrdinaryStatement

/-! # The ordinary branch of the comparison at the ambient simple datum -/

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
open Filter
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global
open Spectral.AdelicTwist.Stability
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram
set_option maxRecDepth 4500
set_option maxHeartbeats 2500000

theorem criticalOrdinary : CriticalOrdinaryStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} := by
  intro principal connected proper descentAt levelAt fibre fibres torus rank cover fixed parameter
    hecke cor levels descent term sum compare split radius joint ordinary discrete partition mult fib
    sigma level sums weyl endo P E assembled deg Z _ _ D K ram Idx θ spectrum Idx₀ Δ Ω B₁ P₀ inputs C'
    J res e P₁ H φ G t c q i qs O I R S e₀ aux agree V _ _ _ _ _ _ κ L _ _ norm common chars full
  have ht : 0 ≤ t := (cor levels descent term sum compare D).1 φ
  obtain ⟨stab, unit, active, matchAt⟩ := principal connected proper levels descent term sum Ω inputs
    i P₁ qs
  obtain ⟨Raux, aux⟩ := aux
  have trace := stab.trace t ht
  obtain ⟨C₀, exp, _⟩ := (descent levels G.X.U G.X.D G.X.levels G.X.V (I t) (R t) trace).2.2.1
  have heq : C₀ = G.invariant t := by
    apply LinearMap.ext
    intro f
    obtain ⟨U, ⟨fU, rfl⟩, hU, same⟩ := ((G.X.eventually_atLevel levels f).and
      ((eventually_ge_atTop G.X.V).and agree)).exists
    exact (exp.group U hU fU).symm.trans (same fU)
  rw [heq] at exp
  obtain ⟨C, R', C'', expanded, spec, eq, use⟩ := levelAt fibre hecke cor levels
    descent term sum compare split radius joint ordinary discrete partition mult fib sigma level
    sums weyl endo E assembled deg J res e O I R S stab exp L norm common chars full
  refine ⟨C, R', C'', expanded, spec, eq, ?_⟩
  intro M₀ hs ha h R₀ _ ξ A T j D₀ ψ H₀ B₀ X identities exc coeff
  obtain ⟨W, single, descend⟩ := (descentAt fibres torus rank cover fixed parameter h E J e ξ
    A T X exc).2.2
  refine ⟨W, single, ?_⟩
  intro op st F products stable atLevels
  refine (use M₀ hs ha h ξ B₀ X F identities coeff ?_).2 (descend op st hs products stable)
  intro f
  obtain ⟨U, hu, hU, fU, hf⟩ := ((atLevels f).and_eventually
    ((eventually_ge_atTop G.X.V).and (G.X.eventually_atLevel levels ⟨f.val, f.property.1⟩))).exists
  obtain ⟨rad, reg, ell⟩ := hu hU fU hf
  obtain ⟨⟨Y, matched⟩, principalEq⟩ := matchAt t ht (R' t) (C'' t) (expanded.stable t ht)
    Raux (C' t e.val) aux U hU fU
  let Y₀ : O.Tests := fun j => includeLevel (Y j)
  have hmatches : O.Matching U fU Y₀ := fun j _ => matched j
  refine ⟨U, hU, fU, Y₀, e₀, hf, hmatches, rad, active U, unit, ?_, reg, ell Y matched⟩
  have key := principalEq Y₀ hmatches q
  exact DFunLike.congr_fun (key.trans (congrArg
    (fun z : G.X.D.space => Finsupp.mapDomain q ((C' t e.val) z)) hf)) c

end Langlands.Endoscopy.Tempered
