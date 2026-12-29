import Langlands.Endoscopy.GlobalPacket.Exhaustion.SimpleAssembly

/-! # Discrete comparison from stabilization and packet transfer -/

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
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
universe r u v w q t z k i p b m y v' p' r' g' d' w' m' n'

/-- Apply the local and Hilbert space comparison results uniformly to every
simple site, keeping the stabilization, spectral and packet inputs explicit. -/
def AssemblyResultsStatement : Prop :=
  SpectralStabilizationStatement.{v,w,v,w,0,q,t,z} →
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  HeckeConstituentStatement.{v,w} → HeckeRealizationStatement.{v,w} → HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    (W : Formula.{v,w,v,w,0,q} B d), W.Induction →
    Formula.Separation.{v,w,v,w,0,q,t,z} W N →
    U.Conclusion ∧ ∀ (A₀ : U.Comparison)
      {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
      (Φ : HeckeParameter X E C n) (O : AutomorphicModel X.D),
      HeckeDiagram.Twisted.ComparisonData.ParameterData Φ S N d O →
      ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y ∧
      ∀ (Z : P.SimpleSites) (R : HeckeRanks F E C) (Q : Z.Spectra Φ R),
        let J := Z.family Φ U.ordinary Y.W'
        R.Below n → J.Frames → HeckeSystem.SimpleFamily.LocalModels.{k,0,0,i,p,b,m,y} J →
        ∀ j : Z.simple, let G₀ := J.stage j
        let G := (Q.family U.ordinary Y.W').stage j
        let s := P.site j.val
        letI := Z.affine j.val
        letI := Z.finiteType j.val
        let a := Q.model j
        PrincipalPlaces G.X →
        G₀.Decomposition ∧ (∀ ψ, G.inside ψ = G₀.inside ψ) ∧ Nonempty (PrincipalMatching G.X) ∧
        ∀ L : PrincipalMatching G.X,
          let B' := L.system (D.proper s)
          let rows := fun ψ : LinearParameters C n => L.rows (D.proper s) (G.stable (Φ.t ψ))
            (Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j).C'
          SiteComparison.{k,v',p',r',g',d',w',m',n'} G G₀.D a.H (regular := a.M.classes)
            (D.C s).invariant B' rows

end Langlands.Endoscopy.GlobalPacket.Exhaustion
