import Langlands.Stabilization.Global.HeckeFromMWParameters

/-! # An independent level formula for the correction to the simple traces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
universe r u v w k

namespace LevelCorrections
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R)
    (V : (Z.family Φ U.ordinary Y.W').system.Fam)
    (L : Finset (FinitePlace F)) (ψ : LinearParameters C n)

/-- A product site retains its stable row. A simple site uses the
regular inducing sum and all the proper endoscopic rows at one level. -/
def Row (e : B.J) (z : ℂ) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  let f := P.system.representatives J.datum J.ell J.σ V e
  if h : e ∈ Z.simple then
    let j : Z.simple := ⟨e,h⟩
    let G := J.stage j
    letI := Z.affine j.val
    letI := Z.finiteType j.val
    let a := Q.model j
    let t := Φ.t ψ
    let c := Φ.c ψ
    let ht := Φ.t_nonneg ψ
    let H := Z.properSystem Φ R U.ordinary j t ht (Q.products j t ht) Y.expansions
    ∃ (hl : G.X.V ⊆ L) (l : G.X.Level L), includeLevel l = f ∧
      ∃ g : H.B.Tests, H.B.Matching L l g ∧
        let δ := a.discrete.level L hl
        z = a.H.remainder δ (δ.fibre (G.T.transfer.val ∘ classOf) t c) l -
          ∑ i ∈ H.B.active L, H.B.iota i * (H.B.Y i).component
            (G.T.transfer.val ∘ (H.B.M i).T.transfer.val) (H.C' i) c (g i)
  else z = Φ.form (P.system.M e).T.transfer.val (fun t => Y.W' t e) ψ f

/-- Compute the weighted correction over the actual finite support. -/
def Value (z : ℂ) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  let s := P.system.support J.datum J.ell J.σ V
  ∃ b : B.J → ℂ, (∀ e ∈ s, Row U Y Q V L ψ e (b e)) ∧ z = ∑ e ∈ s, P.system.iota e * b e

end LevelCorrections

/-- A common level works eventually for all parameters, independently
of the choices of matching representatives for the proper systems. -/
def LevelCorrectionsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R)
    (A₀ : U.Comparison), U.AtParameters A₀ Y →
    let J := Z.family Φ U.ordinary Y.W'
    ∀ V : J.system.Fam, ∀ᶠ L : Finset (FinitePlace F) in atTop,
      ∀ (ψ : LinearParameters C n) (z : ℂ), LevelCorrections.Value U Y Q V L ψ z ↔
        z = J.corrections ψ (Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)) V

end Langlands.Endoscopy.GlobalPacket.Exhaustion
