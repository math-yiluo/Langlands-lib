import Langlands.Endoscopy.Tempered.CriticalTwistStatement
import Langlands.Stabilization.Global.HeckeFromMWParameters

/-! # The critical twisted comparison at an MW parameter -/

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
/-- Use the parameter expansion of the adelic formula on the assembled
seed. The regular regrouping is needed only on displays of nonzero pairs. -/
def CriticalMWStatement : Prop :=
  SpectralStabilizationStatement.{v₁,w₁,v₁,w₁,0,q₁,t₁,z₁} →
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  HeckeConstituentStatement.{v₁,w₁} → HeckeRealizationStatement.{v₁,w₁} →
  HeckeRealization.Laws.{v₁,w₁} →
  ∀ (h : SigmaStatement) {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N)
    {K : AdelicLevels E.setting.K Z.G} {ram : Finset (FinitePlace E.setting.K)} {Idx : Type w₁}
    {θ : AdelicTwist E.setting.K Z.G} {S : AdelicSpectrum.{v₁,w₁} θ K ram Idx}
    {Idx₀ : Type u₁} {Δ : Diagram.{r₁,u₁} E.setting.K Idx₀} {O : HeckeDiagram Δ}
    {B₀ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} (P₀ : O.Twisted B₀)
    {N : AdelicSpectralNorms θ} {d : Idx → ℂ} (U : P₀.ComparisonData N d)
    (W : Formula.{v₁,w₁,v₁,w₁,0,q₁} B₀ d), W.Induction →
    Formula.Separation.{v₁,w₁,v₁,w₁,0,q₁,t₁,z₁} W N →
    ∀ (O₀ : AutomorphicModel Z.D),
    HeckeDiagram.Twisted.ComparisonData.ParameterData D S N d O₀ →
    let H := P₀.system
    let φ := E.linear assembled deg
    let t := D.t φ
    let c := D.c φ
    let L := levi U.chart U.model U.reference
    1 < φ.val.val.card ∧ U.Conclusion ∧
    ∃ (A₀ : U.Comparison) (Y₀ : P₀.SpectralExpansion D N d O₀), U.AtParameters A₀ Y₀ ∧
    ∀ (sites : P₀.SimpleSites),
    let J := sites.family D U.ordinary Y₀.W'
    (∀ e : J.simple, ∃ A : Coefficient.GlobalData E.setting.K (J.datum e.val),
        A.projection = (B₀.globalData e.val).projection ∧ HEq A.G (B₀.globalData e.val).G ∧
        HEq A.H (B₀.globalData e.val).H ∧ H.iota e.val = (arthurCoefficient A : ℂ)) ∧
    ∀ (e : J.simple) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group),
      let ψ := CriticalRow.ambientImage (J.datum e.val) ξ
      (∀ u, B₀.a (ξ u).val.2 = 1) → B₀.L.twist ^ 2 ∈ B₀.L.dual →
      Reductive ψ.centralizer → neutral ψ.centralizer = ψ.centralizer →
      Nonempty (TwistedBarred B₀.L ψ) ∧
      ∀ (T : TwistedBarred B₀.L ψ) (Y : TwistedValues Z T)
        (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ),
        let sign := fun _ : Unit => ((Y.sign : ℤ) : ℂ)
        (∀ f : Z.D.space, ∃ᶠ V : Finset (FinitePlace E.setting.K) in atTop,
          IsUnitOff K.L V (Y₀.e f).val →
          ∀ (fV : Z.Level V) (a : Display (X := Z) S d V), includeLevel fV = f →
          (∀ p ∈ a.pairs, S.part d V p.1 p.2 ≠ 0) →
          let δ := joint U.chart N a
          L.DiscreteBlocks D δ ∧
          Nonempty (RegularAt.{p₁,p₂,0,0} L δ (δ.fibre (id ∘ classOf) t c) fV (I := Unit)
            (S := fun _ => T.fibre) (fun _ => Y.weyl) 1 2 sign (fun _ => Y.op f))) →
        (∀ (f : Z.D.space) (F : J.system.Fam), J.system.Matches f F.val →
          Nonempty (EllipticAt.{p₁,p₂,p₃,0} (H.support J.datum J.ell J.σ F) H.iota
            (fun j => predicted J φ M₀ j (J.system.member j F)) T.group (fun _ : Unit => Y.reps)
            h.constants 1 2 (T.proj (twistedInclusion B₀.L ψ ψ.distinguished)).val 1 sign
            (fun _ => Y.endo f))) →
        (∃ X : TwistedBalance.Expansion J φ M₀ Y₀.W h T,
          X.scale = (1 / 2 : ℂ) * ((Y.sign : ℤ) : ℂ) ∧ X.value = Y.value) ∧
        Balanced J φ M₀

end Langlands.Endoscopy.Tempered
