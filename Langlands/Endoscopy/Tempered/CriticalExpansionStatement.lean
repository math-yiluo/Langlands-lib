import Langlands.Endoscopy.Tempered.CriticalPreparedStatement
import Langlands.Endoscopy.Tempered.CriticalRestrictedStatement

/-! # The restricted comparison from expansions at the critical parameters -/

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
universe j l q L J₀ a₂ a₃ a₄ a₅ a₆ a₇ j' v' j₁ b₃ h₁ z₃ e₁

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

namespace CriticalTrace

/-- Keep the selected-site regroupings. On the complement require a
regrouping and intertwining on the support of the component coefficient
only if induction, transfer or the prediction detects the site. -/
def onSupport
    {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    (M : ∀ j : Z.simple, (Z.family Φ h Y.W').system.Test j.val →ₗ[ℂ] ℂ) :
    Criteria.{B,V₁} (Z.family Φ h Y.W') :=
  let J := Z.family Φ h Y.W'
  let t := Φ.t φ
  let c := Φ.c φ
  let tests := atExpansion.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y Q h φ hs ha σ M
  { tests with other := fun j =>
      let G := J.stage j
      let q := G.T.transfer.val
      let ht := Φ.t_nonneg φ
      let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
      let _ := Z.affine j.val
      let _ := Z.finiteType j.val
      let a := Q.model j
      let detected := (∃ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V),
        let δ := a.discrete.level V hv
        ∃ z ∈ δ.fibre (q ∘ classOf) t c, ∃ k : a.H.family.Pair,
          ((selected (δ.label z) G.X.U.K V a.H.B (a.H.terms V)).selected k.1).Nonempty) ∨
        (∃ e, ∃ g : (U.B.Y e).D.space, g.val ∈ (U.B.Y e).D.symmetric (U.σ e) ∧
          (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c g ≠ 0) ∨ M j ≠ 0
      detected → ∃ (R₀ : Type V₁) (_inst : Group R₀)
        (ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀) (p : FinitePlace F)
        (L : ComponentForms ψ (P.system.Y j.val).D (J.σ j.val) p),
        (∀ x, i L σ x ≠ 0 → L.op hs x = L.endo hs (ψ.s * x)) ∧ tests.regroup j L }

end CriticalTrace

open CriticalTrace

/-- Data before specialization at the parameter. Once a comparison and
expansion are produced, the local realization, prediction and branch
conditions must hold for that very expansion. -/
def CriticalRow.Expansion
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
          (A : E.Realization J e ξ) (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ),
          atTwist.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} U Y₀ sites σ φ e ξ M₀ ∧
          E.Branches.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,b₁,z₂} hs ha σ assembled deg J e ξ A
            (onSupport.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y₀ Q U.ordinary φ hs ha σ M₀)

/-- Provide expansions at the requested degree under the strictly smaller
conclusions and the row's finite and spectral tests. -/
def CriticalDomain.Expansions
    {F : Type u} [Group F] [TopologicalSpace F] {L : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)
    (spectral : Index (Quadratic F) → Prop) (N : ℕ) : Prop :=
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    (H : Index (Quadratic F)), H.degree = N →
  ∀ (P : CriticalSite L H) (E : P.Row), 𝒜 P E →
  ∀ (assembled : E.simple.Assembled), E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
  ∀ (deg : P.place.CriticalDegree E.setting E.simple), P.Lower spectral →
    E.Expansion.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁}
      hs ha σ assembled deg

/-- The restricted step and its projected finite tests from simultaneous
adelic expansions, before tempered scalar removal. -/
def CriticalExpansionStatement : Prop :=
  SpectralStabilizationStatement.{v₁,w₁,v₁,w₁,0,q₁,t₁,z₁} →
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  HeckeConstituentStatement.{v₁,w₁} → HeckeRealizationStatement.{v₁,w₁} →
  HeckeRealization.Laws.{v₁,w₁} →
  FamilyHeckeLemmas.{B,0,0,0,V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁} →
  FamilyCofinalLemmas.{B,0,0,0,V₁,d₁,a₁,b₂,c₁,y₁,n₁} →
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (A : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (late spectral : Index (Quadratic F) → Prop) (H₀ : Index (Quadratic F)),
    𝒜.Expansions.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁}
      spectral H₀.degree →
    let C := 𝒜.comparisons.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q}
      late spectral
    ∀ H, H.degree = H₀.degree → (A.componentClaims C).Below H → C.restricted H ∧
    ∀ (site : CriticalSite A H) (E : site.Row), 𝒜 site E →
      let P := site.place
      ∀ [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H],
        P.B.Presents P.x → P.CriticalDegree E.setting E.simple ∧
        ∃ y, E.Selects y ∧
          E.FiniteAt.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            j,l,q,L,J₀,a₂,a₃,a₄,a₅,a₆,a₇,j',v',j₁,b₃,h₁,z₃,e₁} y

end Langlands.Endoscopy.Tempered
