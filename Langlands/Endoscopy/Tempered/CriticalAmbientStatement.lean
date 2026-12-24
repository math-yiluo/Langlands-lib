import Langlands.Endoscopy.Tempered.CriticalTwistStatement
import Langlands.Stabilization.Global.HeckeHypothesis
import Langlands.Stabilization.Global.HeckeParameterSplit

/-! # The critical twisted comparison from the adelic pair identity -/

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

/-- Specialize the adelic pair identity and the classification of selected discrete
blocks to the same critical parameter and the same simple family. -/
def CriticalAmbientStatement : Prop :=
  HeckeHypothesisStatement.{r₁,u₁,v₁,w₁} → HeckeHypothesis.Laws.{r₁,u₁,v₁,w₁} →
  HeckeParameterSplitStatement.{0,0,B,0} → HeckeCorollaryStatement.{0,B} →
  HeckeDescentStatement → HeckeTermStatement → HeckeSumStatement.{0,0} →
  HeckeComparisonStatement.{0,0} → HeckeSplitStatement.{0,0,0,0} →
  HeckeJointStatement.{0,0,0,0} → HeckeOrdinaryStatement.{0} → HeckeDiscreteStatement.{0} →
  CriticalTwistStatement.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
    0,V₁,0,p₁,p₂,p₃,0,0} →
  TwistedBalanceStatement.{B,0,0,V₁} → TwistedSigmaStatement.{0,V₁} →
  FibreComparisonStatement.{0,V₁} → LevelComparisonStatement.{p₁,p₂,p₃,0,0,0,0,V₁,B,0} →
  LevelSumsStatement.{p₁,p₂,p₃,0,0,0} → WeylRegroupingStatement.{p₁,p₂} →
  EndoscopicRegroupingStatement.{p₁,p₂,p₃} →
  ∀ (h : SigmaStatement) {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N)
    {K : AdelicLevels E.setting.K Z.G} {ram : Finset (FinitePlace E.setting.K)} {Idx : Type w₁}
    {θ : AdelicTwist E.setting.K Z.G} {S : AdelicSpectrum.{v₁,w₁} θ K ram Idx}
    {Idx₀ : Type u₁} {Δ : Diagram.{r₁,u₁} E.setting.K Idx₀} {O : HeckeDiagram Δ}
    {B₀ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} (P₀ : O.Twisted B₀)
    (C₀ : Z.TestChart θ K) (M : AdelicDiscreteModel θ)
    (r₀ : Label E.setting.K Z.G M.induction.hsmooth) (N : AdelicSpectralNorms θ) (d : Idx → ℂ)
    (I : ℝ → Z.D.space →ₗ[ℂ] ℂ) (R : ℝ → Z.U.LevelParts Z.D) (ε : TorusRootNumbers E.setting.K),
    HasArtinProduct ε → (∀ j, ∃ a : HeckeWhittaker.Data E.setting.K, P₀.OrbitalCharts j (a.epsilon ε)) →
    (∀ z ∈ canonicalSubgroup E.setting.K Z.G, Z.D.θ z = z⁻¹) →
    O.Inputs → P₀.system.Admissible → (∀ t, 0 ≤ t → ExpandsAt Z.V (I t) (R t)) →
    M.Realizes K S N d → AtLevels C₀ M r₀ N S d I → B₀.Inputs N → HeckeRegroup.PreservesSize B₀ N →
    B₀.SpectralIdentity d → D.SeparatesBlocks →
    let H := P₀.system
    let φ := E.linear assembled deg
    let t := D.t φ
    let c := D.c φ
    let L := levi C₀ M r₀
    1 < φ.val.val.card ∧ (∀ j, H.iota j = (arthurCoefficient (B₀.globalData j) : ℂ)) ∧
    ∃ C R' C', H.Expansions I R P₀.forms C R' C' ∧ H.Specializes D id C C' ∧
    ∀ (J : H.SimpleFamily D C' B₀.L B₀.a),
    (∀ j, (J.datum j).group = (B₀.datum j).datum.group ∧ (J.datum j).s = (B₀.datum j).datum.s) →
    ∀ (e : J.simple) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group),
      let ψ := CriticalRow.ambientImage (J.datum e.val) ξ
      (∀ u, B₀.a (ξ u).val.2 = 1) → B₀.L.twist ^ 2 ∈ B₀.L.dual →
      Reductive ψ.centralizer → neutral ψ.centralizer = ψ.centralizer →
      (∃ A : Coefficient.GlobalData E.setting.K (J.datum e.val),
        A.projection = (B₀.globalData e.val).projection ∧ HEq A.G (B₀.globalData e.val).G ∧
        HEq A.H (B₀.globalData e.val).H ∧ H.iota e.val = (arthurCoefficient A : ℂ)) ∧
      Nonempty (TwistedBarred B₀.L ψ) ∧
      ∀ (T : TwistedBarred B₀.L ψ) (Y : TwistedValues Z T)
        (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ),
        let sign := fun _ : Unit => ((Y.sign : ℤ) : ℂ)
        (∀ f : Z.D.space, ∀ᶠ V : Finset (FinitePlace E.setting.K) in atTop,
          ∀ U : Display (X := Z) S d V,
            let δ := joint C₀ N U
            (∀ t, 0 ≤ t → L.AtRadius δ t (I t)) →
            L.DiscreteBlocks D δ ∧
            ∀ fV : Z.Level V, includeLevel fV = f →
              Nonempty (RegularAt.{p₁,p₂,0,0} L δ (δ.fibre (id ∘ classOf) t c) fV (I := Unit)
                (S := fun _ => T.fibre) (fun _ => Y.weyl) 1 2 sign (fun _ => Y.op f))) →
        (∀ (f : Z.D.space) (F : J.system.Fam), J.system.Matches f F.val →
          Nonempty (EllipticAt.{p₁,p₂,p₃,0} (H.support J.datum J.ell J.σ F) H.iota
            (fun j => predicted J φ M₀ j (J.system.member j F)) T.group (fun _ : Unit => Y.reps)
            h.constants 1 2 (T.proj (twistedInclusion B₀.L ψ ψ.distinguished)).val 1 sign
            (fun _ => Y.endo f))) →
        (∃ X : TwistedBalance.Expansion J φ M₀ C h T,
          X.scale = (1 / 2 : ℂ) * ((Y.sign : ℤ) : ℂ) ∧ X.value = Y.value) ∧
        Balanced J φ M₀

end Langlands.Endoscopy.Tempered
