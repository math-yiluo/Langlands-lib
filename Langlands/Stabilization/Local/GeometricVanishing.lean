import Langlands.Stabilization.Local.InsertedTests
import Langlands.Stabilization.Spectral.AdelicUnitSum

/-! # Vanishing of the inserted geometric sum in MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4500
open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical FourierTransform Topology RealInnerProductSpace
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.GeometricVanishing

open Descent Weighted PadicInduction AdelicInduction
open PeakHecke PeakPassage LeviPeak CentralComparison EndoscopicFrequency
universe v w v' w' u

open MixedDescent FiniteEpsilon

structure Inputs : Prop where
  tests : InsertedTests.Statement.{v,w,v',w',u}
  data : InsertedTests.Inputs.{v,w,v',w',u}
  unit : AdelicUnitSumStatement.{v,w}
  stability : SourceStabilityLaws.{0}
  proper : AdelicProperComparisonStatement.{v,w,v',w',u}
  reduction : AdelicTraceReductionStatement.{v,w,v',w',u}

/-- Conditions for returning to the geometric side after the comparison
on discrete pairs, at the original level of the decomposed test. -/
structure Presentation {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} {R : ProperLeviMap D E}
    {V : Finset (FinitePlace F)} (C : Family R V) (f : C.Test) where
  K : AdelicLevels F G
  ram : Finset (FinitePlace F)
  level : ram ⊆ V
  I : Type w
  S : AdelicSpectrum.{v,w} D K ram I
  B : AdelicEndoscopicFamily.{v,w,v',w',u} S
  P : AdelicDiscreteModel D
  N : AdelicSpectralNorms D
  d : I → ℂ
  realizes : P.Realizes K S N d
  inputs : B.Inputs N
  exhaustive : B.Exhausts false
  compatible : ∀ X, CentralTransfer.Compatible B (P.B.lift X)
  counted : CountedDiscreteSpectrum P.induction.hsmooth
    (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG)
  countedLevi : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ
  L : AdelicDiscreteModel E
  J : AdelicLevels F M
  A : Infinity E
  ev : A.Forms
  fin : FiniteDescent.Realized C
  links : A.Links
  evaluates : A.Evaluates ev
  g : A.Test
  Q : GeometricComparison.Expansion R K V
  t : Q.main.B.ordinary.Q
  U : CuspidalInsertion.Side C A
  geometric : Q.Conditions C A ev f g t U
  b : P.A → D.Test
  unit : ∀ p, IsUnitOff K.L V (b p).val
  insert : ∀ p e (r : D.Test), r.val = insertAway K V (b p) e →
    ∃ W, V ⊆ W ∧ InsertedTests.Level R B P N d L J W r
  Z : ∀ p, B.TraceExpansion false (S.trace d) V (b p)
  ambient : TraceInsertion.Ambient Q B P d b Z
  domain : ComparisonDomain
  H : B.Intervals
  finiteRows : FiniteRows domain C.A H
  infiniteRows : InfiniteRows H
  induction : ∀ p, Hypotheses domain C.A (Z p).proper
  weighted : ∀ p, (Z p).WeightedTransfer H

/-- Equation (2) of X.7.7 and its form as a finite sum of transferred
coefficients on the selected Levi. -/
def Statement : Prop :=
  Inputs.{v,w,v',w',u} → ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} {R : ProperLeviMap D E}
    {V : Finset (FinitePlace F)} {C : Family R V} {f : C.Test}
    (Y : Presentation.{v,w,v',w',u} C f),
    (∀ p, Y.S.trace Y.d (Y.b p) = Y.B.distribution (Y.b p) ∧ (Y.Z p).difference = 0) ∧
    Y.Q.ordinary = Y.Q.T.endoscopic ∧
    Y.U.geometric Y.Q.main.B Y.t (Y.A.h (S := C) f Y.g) = 0 ∧
    (∑ᶠ O, Y.Q.main.B.invariant O Y.t) = 0 ∧
    Function.HasFiniteSupport (fun O => Y.Q.main.C.AE Y.Q.main.i O Y.t) ∧
    (∑ᶠ O, Y.Q.main.C.AE Y.Q.main.i O Y.t) = 0

#check Presentation
#check Statement

end Langlands.Stabilization.Local.GeometricVanishing
