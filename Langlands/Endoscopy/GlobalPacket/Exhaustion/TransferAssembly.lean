import Langlands.Endoscopy.GlobalPacket.Exhaustion.AssemblyResults
import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticTransfer
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperTransfer

/-! # Discrete comparison from the stable coefficients and inducing terms -/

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
open Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.TraceFormula
universe r u v w q t z k i p b m y v' p' r' g' d' w' m' n' a' u₁ u₂ u₃ o

/-- Compare to the occurring joint display using the local character identities
on the individual stable labels or the two families of lifts at a proper label. -/
def CoefficientComparison {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {C : CuspidalData.{k}} {n : ℕ} (G : HeckeSimple F E C n)
    (D₀ : HeckeDiscrete G.X)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) {J : Type} (B : HeckeSystem G.X J)
    (rows : LinearParameters C n → B.Classes) : Prop :=
  HeckeData.Covers G.X.U.K → LocalInvolutions G.X.D G.σ G.X.U.K →
  (∀ a, G.X.D.CompactAt a) →
  ∀ M : LinearParameters C n → LocalPacket.{v',p',r',g',d',w'} G.X,
    (∀ ψ, let T := M ψ
          let t := G.P.t ψ
          let c := G.P.c ψ
          let q := G.T.transfer.val
          ∀ N : AdelicHaarFactors F G.X.G (sliceUnits G.X) (slicePlaces T.S₀),
            (∀ i ∈ slicePlaces T.S₀, N.localMeasure i = T.measure i) →
            ∀ (S : Finset (FinitePlace F)) (h : G.X.V ⊆ S), T.S₀ ⊆ S →
              let δ := G.D.level S h
              ((Elliptic C ψ.val.val ∨ H.EmptyProper δ (δ.fibre (q ∘ classOf) t c)) ∧
                T.StableAt.{v',p',r',g',d',w',m',n',a'} q c B (rows ψ) G.σ N S) ∨
              T.LiftedAt.{v',p',r',g',d',w',m',n',u₁,u₂,u₃,o} G.D q t c H B (rows ψ) G.σ h) →
    ∃ π : ∀ ψ, (M ψ).Actions G.σ,
      (∀ ψ, (M ψ).Realizes (π ψ)) ∧
      (∀ ψ, ((M ψ).model (π ψ)).Matches G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ)
        H (I (G.P.t ψ)) B (rows ψ)) ∧
      Assembled { G with D := D₀ } (fun ψ => (M ψ).model (π ψ))

/-- Use the inducing rule, separation and rigidity of the same spectral
expansion that produces the stable rows for every simple site. -/
def TransferAssemblyStatement : Prop :=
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
          CoefficientComparison.{k,v',p',r',g',d',w',m',n',a',u₁,u₂,u₃,o} G G₀.D a.H (_regular := a.M.classes)
            (D.C s).invariant B' rows

end Langlands.Endoscopy.GlobalPacket.Exhaustion
