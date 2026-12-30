import Langlands.Endoscopy.Tempered.CriticalPredictionsStatement
import Langlands.Endoscopy.Tempered.CriticalOddStatement
import Langlands.Endoscopy.Tempered.CriticalUnpairedStatement

/-! # Specialization at the singleton with no opposite reflection -/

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
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Spectral.AdelicTwist.Stability
open Spectral.Theorem HeckeRealization
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram CriticalBalance
open Langlands.CompactIwasawa
open Langlands.Endoscopy.Classification WeakGlobalization HarmonicAnalysis

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁ q₁ t₁ z₁ b₁ z₂
universe Z T Q d₁ a₁ b₂ c₁ y₁
universe uχ

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

open SiteDetection CriticalTrace

/-- The selected site has the exceptional Levi expansion. At every other
site detected on the determinant cover, use proper general linear factors. -/
def CriticalRow.Isolated
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple) : Prop :=
  ∃ (Z : HeckeStage E.setting.K) (_af : IsAffineHom Z.G.X.hom)
    (_ft : LocallyOfFiniteType Z.G.X.hom) (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N)
    (K : AdelicLevels E.setting.K Z.G) (ram : Finset (FinitePlace E.setting.K)) (Idx : Type w₁)
    (θ : AdelicTwist E.setting.K Z.G) (S : AdelicSpectrum.{v₁,w₁} θ K ram Idx)
    (Idx₀ : Type u₁) (Δ : Diagram.{r₁,u₁} E.setting.K Idx₀) (O : HeckeDiagram Δ)
    (B₀ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S) (P₀ : O.Twisted B₀)
    (N : AdelicSpectralNorms θ) (d : Idx → ℂ) (U : P₀.ComparisonData N d)
    (W : Formula.{v₁,w₁,v₁,w₁,0,q₁} B₀ d) (O₀ : AutomorphicModel Z.D),
    W.Induction ∧ Formula.Separation.{v₁,w₁,v₁,w₁,0,q₁,t₁,z₁} W N ∧
    HeckeDiagram.Twisted.ComparisonData.ParameterData D S N d O₀ ∧
    ∀ (A₀ : U.Comparison) (Y₀ : P₀.SpectralExpansion D N d O₀), U.AtParameters A₀ Y₀ →
    ∃ (sites : P₀.SimpleSites) (R₁ : HeckeRanks E.setting.K E.setting.E E.setting.C)
      (Q : sites.Spectra D R₁),
      let J := sites.family D U.ordinary Y₀.W'
      let φ := E.linear assembled deg
      letI := sites.affine
      letI := sites.finiteType
      (∀ j, j ∉ sites.simple → (P₀.system.Y j).D.X = ⊥) ∧
      ∃ hK : ∀ b, IsMaximalCompact (J.stage b).X.D.K,
        (∀ b, CanonicalHalfMass (J.stage b).D.reductive (J.stage b).D.atInfinity.1.smooth
          ((J.stage b).D.traceFrame (hK b)).Z) ∧
        ∃ (e : J.simple) (R₀ : Type V₁) (_gr : Group R₀) (ξ : R₀ →* (J.datum e.val).group)
          (A : E.Realization J e ξ) (Ω : Type uχ) (_add : AddCommGroup Ω)
          (Pχ : SiteParity.Data E.setting.C J.simple Ω),
          Pχ.target e = E.L.target ∧ Pχ.det E.simple.param = Pχ.character e ∧
          ReadsCharacters J φ Pχ e ∧
          ∀ U₀ : Finset J.simple, Cover J φ Pχ e U₀ →
          ∃ M : ∀ j : J.simple, j ∈ U₀ → J.system.Test j.val →ₗ[ℂ] ℂ,
          let double := ∀ a, E.L.mult a = 2
          let M₀ := predict J U₀ e double M
          atTwist.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} U Y₀ sites σ φ e ξ M₀ ∧
          let tests := onSupport.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y₀ Q U.ordinary φ hs ha σ M₀
          (∀ j ∈ U₀, j ≠ e → Detected Y₀ Q U.ordinary φ M₀ j →
              ∃ (Rj : Type V₁) (_gj : Group Rj)
                (ψ : ParameterImage (datumLGroup (J.datum j.val)) Rj) (p : FinitePlace E.setting.K)
                (Xj : ComponentForms ψ (P₀.system.Y j.val).D (J.σ j.val) p),
                Nonempty (Determinants (SiteLevi.signsAt E.L (Pχ.target j)) ψ) ∧
                (∃ B₁ : ∀ a, SiteLevi.Factor E.simple E.setting.E a, SiteLevi.Descends B₁ Xj) ∧
                tests.regroup j Xj) ∧
          E.Unpaired.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            V₁,d₁,a₁,b₂,c₁,y₁,b₁,z₂} hs ha σ assembled deg J e ξ A tests

/-- The primary row supplies the principal comparison directly, without
using a doubled elliptic pair at the alternate site. -/
def CriticalIsolatedStatement : Prop :=
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple),
    E.Single → E.L.OddOrthogonal →
    E.Isolated.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,d₁,a₁,b₂,c₁,y₁,uχ} hs ha σ assembled deg →
    E.Reads ∧ E.Principal.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q}

end Langlands.Endoscopy.Tempered
