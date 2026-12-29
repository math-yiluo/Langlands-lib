import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalSystem
import Langlands.Stabilization.Global.HeckeOffImage

/-! # Assembly inputs for the simple terms of spectral stabilization -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 5000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w z i p b m y

/-- Ordinary spectral and endoscopic comparisons for one simple term, before
any application of the local packet formulas. -/
structure AssemblyInputs {F : Type} [Field F] [NumberField F]
    {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{z}} {n : ℕ} (G : HeckeSimple F E C n)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D)
    {J : Type} (B : HeckeSystem G.X J) (Y : ℝ → B.Classes) where
  injective : Function.Injective G.P.c
  exhaustive : G.Exhaustive
  frame : G.D.SpectralFrame
  characters : ∀ S h, (G.D.level S h).Characters G.D.reductive
  full : ∀ S h, (G.D.level S h).Full G.D.reductive
  height : Subsingleton A
  ordinary : H.Ordinary
  admissible : B.Admissible
  trace : ∀ t, 0 ≤ t → ExpandsAt G.X.V (I t) (R t)
  classes : ∀ t, 0 ≤ t → Expands G.X.V (I t) (R t) (G.invariant t)
  comparison : ∀ t, 0 ≤ t → B.ClassIdentity G.T.transfer.val (G.invariant t) (Y t)
  radius : ∀ S h t, 0 ≤ t → H.AtRadius (G.D.level S h) t (I t)

/-- Use one twisted expansion, the models at its simple sites and the local
exclusion data off the parameter image. The larger pair displays select
exactly the original closed fibres. -/
def SimpleInputsStatement : Prop :=
  PrincipalMatchingStatement → PrincipalSystemStatement.{0} →
  HeckeConstituentStatement.{v,w} → HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{z}} {n : ℕ}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Φ : HeckeParameter X E C n) (Y : P.SpectralExpansion Φ N d O)
    (Z : P.SimpleSites) (R : HeckeRanks F E C) (Q : Z.Spectra Φ R) (h : D.Inputs),
    let J := Z.family Φ h Y.W'
    R.Below n → J.Frames → HeckeSystem.SimpleFamily.LocalModels.{z,0,0,i,p,b,m,y} J →
    ∀ j : Z.simple, let G₀ := J.stage j
    let G := (Q.family h Y.W').stage j
    let s := P.site j.val
    letI := Z.affine j.val
    letI := Z.finiteType j.val
    let a := Q.model j
    PrincipalPlaces G.X →
    G₀.Decomposition ∧ (∀ ψ, G.inside ψ = G₀.inside ψ) ∧
    Nonempty (PrincipalMatching G.X) ∧
    ∀ U : PrincipalMatching G.X, ∃ Y' : ℝ → (U.system (D.proper s)).Classes,
      Nonempty (AssemblyInputs G a.H (regular := a.M.classes)
        (D.C s).invariant (D.R s) (U.system (D.proper s)) Y') ∧
      ∀ t (ht : 0 ≤ t), Y' t = U.rows (D.proper s) (G.stable t)
        (Q.proper h Y.expansions t ht j).C'

end Langlands.Endoscopy.GlobalPacket.Exhaustion
