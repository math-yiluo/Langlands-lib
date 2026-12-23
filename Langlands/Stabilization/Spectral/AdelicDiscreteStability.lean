import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicTraceReduction
import Langlands.Stabilization.Spectral.AdelicStableProjection

/-! # Stability of the inductive discrete subtraction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

open Descent

universe v w v' w' u

/-- The inner quasi-split induction step in X.5.8. Geometric vanishing is
assumed on the full trace difference for each decomposed null test. -/
def AdelicDiscreteStabilityStatement : Prop :=
  TripletDescentStatement.{0,u,u,u,u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (A : D.Stability) (M : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    M.Realizes K S N d → B.Inputs N → B.Exhausts true →
    ∀ (H : B.Intervals), H.GeometricInduction →
    ∀ X : ∀ V, ram ⊆ V → ∀ f ∈ A.nullTests K V, B.TraceExpansion true (S.trace d) V f,
    (∀ V hV f hf, (X V hV f hf).WeightedTransfer H) →
    (∀ V hV f hf, (X V hV f hf).proper.Inner) →
    (∀ V hV f hf, (X V hV f hf).difference = 0) →
    let b := B.stableCoefficients A d
    let SI := B.stableDiscrete A (S.trace d)
    S.IsStableSemiFinite A N b ∧ S.trace b = SI ∧
    ∀ V, ram ⊆ V →
      A.StableAt K V SI ∧
      (∀ ν c, S.part b V ν c = S.part d V ν c - B.atPair V ν c) ∧
      (∀ rows, A.DetectedBy K rows → S.RowPeaks N rows → S.SphericalInsertion V →
        ∀ ν c, A.StableAt K V (S.trace (S.part b V ν c))) ∧
      ∀ f : D.Test, IsUnitOff K.L V f.val →
        HasSum (fun ν => ∑' c, M.value K V ν c f 0) (S.trace d f) ∧
        (∀ g : D.Test, M.IsLift K V f g →
          HasSum (fun ν => ∑' c, M.atHeight K V ν c g 0) (S.trace d f)) ∧
        (∀ ν, (Function.support (fun c => S.trace (S.part b V ν c) f)).Finite ∧
          HasSum (fun c => S.trace (S.part b V ν c) f) (S.traceAt b ν f)) ∧
        Summable (fun ν => ‖∑' c, S.trace (S.part b V ν c) f‖) ∧
        HasSum (fun ν => ∑' c, S.trace (S.part b V ν c) f) (SI f)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.AdelicDiscreteStabilityStatement
