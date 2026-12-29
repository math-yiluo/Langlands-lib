import Langlands.Endoscopy.Tempered.CriticalChosenStatement
import Langlands.Stabilization.StandardModel.SiteAway
import Langlands.Endoscopy.Tempered.CriticalCoverStatement

/-! # Predictions on the simple sites at the assembled parameter -/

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
universe Z T Q y d₁ a₁ b₂ c₁ y₁ n₁ g₁
universe uχ

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

open SiteDetection CriticalTrace

/-- The predictions in the twisted and ordinary expansions are chosen
on the finite cover. A site other than the distinguished one receives
zero unless every multiplicity in the row is two. -/
def CriticalTrace.predict
    {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{B}} {n : ℕ} {Z : HeckeStage F} {Idx : Type}
    {H : HeckeSystem Z Idx} {D : HeckeParameter Z K A n} {C' : ℝ → H.Classes}
    {V₀ : Type} [Group V₀] [TopologicalSpace V₀]
    {N : TwistedMatrixLGroup V₀} {a₀ : V₀ → ComplexGL N.n}
    (J : H.SimpleFamily D C' N a₀) (U₀ : Finset J.simple) (e : J.simple) (double : Prop)
    (M : ∀ j : J.simple, j ∈ U₀ → J.system.Test j.val →ₗ[ℂ] ℂ)
    (j : J.simple) : J.system.Test j.val →ₗ[ℂ] ℂ :=
  if hj : j ∈ U₀ ∧ (j = e ∨ double) then M j hj.1 else 0

/-- Make the predictions once the cover is available. When some block
has multiplicity different from two, lower sources are required only
at a detected site on the cover distinct from the distinguished one. -/
def CriticalRow.Predictions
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
          (¬ double → R₁.Below E.setting.N ∧
            ∀ j ∈ U₀, j ≠ e → Detected Y₀ Q U.ordinary φ M₀ j →
              Sources Y₀ Q U.ordinary φ M₀ Pχ E.simple j) ∧
          (E.regime = .regular → 2 ≤ Fintype.card E.index →
            ∀ j ∈ U₀, j ≠ e → Detected Y₀ Q U.ordinary φ M₀ j →
              SiteParity.Second Pχ E.simple e j E.regime →
              ∃ (Rj : Type V₁) (_gj : Group Rj)
                (ψ : ParameterImage (datumLGroup (J.datum j.val)) Rj) (p : FinitePlace E.setting.K)
                (Xj : ComponentForms ψ (P₀.system.Y j.val).D (J.σ j.val) p),
                Nonempty (Determinants (SiteLevi.signsAt E.L (Pχ.target j)) ψ) ∧
                (∃ B₁ : ∀ a, SiteLevi.Factor E.simple E.setting.E a, SiteLevi.Descends B₁ Xj) ∧
                tests.regroup j Xj) ∧
          E.Branches.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,b₁,z₂} hs ha σ assembled deg J e ξ A
            (tests.chosen Pχ.character e)

/-- Require these inputs at the same rows and with the same smaller
degree hypotheses as for the simultaneous expansions. -/
def CriticalDomain.Predictions
    {F : Type u} [Group F] [TopologicalSpace F] {L : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)
    (spectral : Index (Quadratic F) → Prop) (N : ℕ) : Prop :=
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    (H : Index (Quadratic F)), H.degree = N →
  ∀ (P : CriticalSite L H) (E : P.Row), 𝒜 P E →
  ∀ (assembled : E.simple.Assembled), E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
  ∀ (deg : P.place.CriticalDegree E.setting E.simple), P.Lower spectral →
    E.Predictions.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,uχ}
      hs ha σ assembled deg

/-- Assemble the expansion across the degree from the finite predictions. -/
def CriticalPredictionsStatement : Prop :=
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (A : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (spectral : Index (Quadratic F) → Prop) (N : ℕ),
    𝒜.Predictions.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,uχ}
      spectral N →
    𝒜.Expansions.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁}
      spectral N

end Langlands.Endoscopy.Tempered
