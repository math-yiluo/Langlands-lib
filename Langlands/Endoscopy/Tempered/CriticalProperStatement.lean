import Langlands.Stabilization.Global.HeckeFromMWParameters
import Langlands.Stabilization.StandardModel.LevelComparison
import Langlands.Stabilization.StandardModel.EllipticFamilies

/-! # The ordinary comparison on the proper system of the parameter expansion -/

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

open Filter
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global
open Spectral.AdelicTwist.Stability
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram

set_option maxRecDepth 5500
set_option maxHeartbeats 4000000
universe r u v w z b p₁ p₂ p₃

/-- At a simple site the prediction is restored at the principal datum.
The remaining terms come from the proper system of the same expansion. -/
def CriticalProperStatement : Prop :=
  HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{z}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n),
    let J := Z.family Φ h Y.W'
    ∀ (M : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ) (j : J.simple),
    let G := J.stage j
    let q := G.T.transfer.val
    let t := Φ.t φ
    let c := Φ.c φ
    let ht := Φ.t_nonneg φ
    let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
    let _ := Z.affine j.val
    let _ := Z.finiteType j.val
    let a := Q.model j
    let value := fun (g : U.B.Tests) e =>
      (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c (g e)
    let dist := distributions J φ M j
    (dist.zeroR = dist.zeroS ↔ ∀ f : J.system.Test j.val,
      ∃ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V) (fV : G.X.Level V) (g : U.B.Tests),
        includeLevel fV = ⟨f.val, f.property.1⟩ ∧ U.B.Matching V fV g ∧
        let δ := a.discrete.level V hv
        a.H.remainder δ (δ.fibre (q ∘ classOf) t c) fV =
          (∑ e ∈ U.B.active V, U.B.iota e * value g e) + M j f) ∧
    ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,b,0})
      (σ : SigmaStatement) (Ac : Coefficient.GlobalData F (J.datum j.val))
      {R₀ : Type b} [Group R₀] {ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀}
      {p : FinitePlace F} (L : ComponentForms ψ (P.system.Y j.val).D (J.σ j.val) p)
      (W : Fibres L),
      let H₀ := outerStabilizer (J.datum j.val) ψ
      let S₀ := (L.terms hs ha).S
      let sign := fun x : S₀ => (((L.terms hs ha).sign x : ℤ) : ℂ)
      L.Identities hs ha → P.system.iota j.val = (arthurCoefficient Ac : ℂ) →
      (∀ f : J.system.Test j.val, ∃ᶠ V : Finset (FinitePlace F) in atTop,
        ∀ (hv : G.X.V ⊆ V) (fV : G.X.Level V), includeLevel fV = ⟨f.val, f.property.1⟩ →
        let δ := a.discrete.level V hv
        Nonempty (RegularAt.{p₁,p₂,0,0} a.H δ (δ.fibre (q ∘ classOf) t c) fV (I := S₀)
          W.weyl H₀.index 1 sign (fun x y => W.op x y f)) ∧
        ∀ g : ∀ e, (U.B.Y e).Level V,
          (∀ e, (U.B.M e).Matches (includeLevel fV) (includeLevel (g e))) →
          let val := value (fun e => includeLevel (g e))
          Nonempty (EllipticAt.{p₁,p₂,p₃,0} (insert none ((U.B.active V).image some))
            (fun e => e.elim 1 U.B.iota) (fun e => e.elim (M j f) val) (I := S₀)
            L.barred.group W.reps σ.constants H₀.index 1 (L.barred.proj ψ.distinguished).val
            ψ.s sign (fun x y => W.endo x y f))) →
      Grouped L hs ha σ dist (classicalConstant H₀ ψ.Components) W ∧
      (Descends L hs W → ClassicalComparison J φ M hs ha σ j Ac L)

end Langlands.Endoscopy.Tempered
