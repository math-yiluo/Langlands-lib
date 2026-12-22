import Langlands.Stabilization.Global.HeckeAmbient
import Langlands.Stabilization.Global.HeckeWeights

/-! # Preliminary comparison on the simple endoscopic groups -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u i w v k

/-- The general trace, Hecke and character implications used for the induction
step. The lower-degree hypotheses are separate. -/
structure PreliminaryLemmas : Prop where
  levels : HeckeLevelsStatement
  descent : HeckeDescentStatement
  term : HeckeTermStatement
  sum : HeckeSumStatement.{i,0}
  fixed : FixedRadiusStatement.{v,0,k}
  joint : HeckeJointStatement.{v,0,k,0}
  ordinary : HeckeOrdinaryStatement.{v}
  discrete : HeckeDiscreteStatement.{0}
  split : HeckeSplitStatement.{v,k,0,i}
  blocks : HeckeBlocksStatement.{u}
  induction : HeckeInductionStatement.{u,v,k}
  reduction : HeckeReductionStatement.{u,v,k,i}
  ambient : HeckeAmbientStatement.{u,v,k}
  projection : FamilyProjectionStatement.{w,i,0,0,0,0,0}
  families : HeckeFamilyStatement.{w,i,0,0,0,0,0}
  multiplicity : HeckeMultiplicityStatement.{0}
  leading : LeadingOrbitSumsStatement.{i,i,0,0,0}
  positive : HeckePositiveStatement.{w,i,0,i,0}
  weights : HeckeWeightsStatement.{u,i,w}

namespace HeckeSystem.SimpleFamily

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
  (J : B.SimpleFamily P C' L a)

/-- The ambient stabilization with the expansions and specialization of
Corollary 3.3.2, together with the linear and ordinary spectral inputs. -/
structure Preliminary [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    (R : HeckeRanks F K A) where
  I : ℝ → Z.D.space →ₗ[ℂ] ℂ
  U : ℝ → Z.U.LevelParts Z.D
  S : ℝ → B.Forms
  C : ℝ → Z.U.ClassParts Z.D
  U' : ℝ → B.Levels
  stabilization : B.Stabilizes I U S
  expansions : B.Expansions I U S C U' C'
  comparison : B.Specializes P id C C'
  symmetric : B.SymmetricTransfer J.σ
  M : AutomorphicModel Z.D
  classifies : P.Classifies M
  separates : P.Separates
  V : Type v
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [finiteDim : FiniteDimensional ℝ V]
  [measurable : MeasurableSpace V]
  [borel : BorelSpace V]
  κ : Type k
  [finite : Fintype κ]
  H : HeckeLevi Z V κ
  [regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
  linear : ∀ t, 0 ≤ t → ∀ T, Z.V ⊆ T → ∃ D : HeckeJoint Z T,
    H.AtRadius D t (I t) ∧ H.GLLabels P M D
  product : ∀ t, 0 ≤ t → ∀ c e, e ∉ J.simple →
    ∀ f : (B.Y e).D.space, f.val ∈ (B.Y e).D.symmetric (J.σ e) →
    (B.Y e).component (B.M e).T.transfer.val (C' t e) c f ≠ 0 → P.ProductSource R t c
  proper : ∀ (t : ℝ), 0 ≤ t → ∀ e : J.simple, (J.stage e).ProperSystem.{u,i} R t
  spectral : ∀ t ht (e : J.simple),
    (J.stage e).SpectralSystem.{u,v,k,i} R t (proper t ht e)

/-- The nonnegative character argument requires finite multiplicities,
finiteness on each Hecke type and the local leading-row construction. -/
def CharacterInputs : Prop :=
  ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c →
    J.FiniteMultiplicity t c ∧ J.Bounded t c ∧
    ∀ M : J.Models t c, (J.expansion t c M).Isolates

/-- At a label outside the simultaneous parameter image, the product
terms vanish and the entire endoscopic sum becomes a sum of traces. -/
structure OffImage (t : ℝ) (c : Z.U.CA Z.D) : Prop where
  products : ∀ e, e ∉ J.simple → ∀ f : (B.Y e).D.space,
    f.val ∈ (B.Y e).D.symmetric (J.σ e) →
    (B.Y e).component (B.M e).T.transfer.val (C' t e) c f = 0
  reduction : ∀ e : J.simple, (J.stage e).Reduced t c
  weighted : ∀ (Y : J.system.Fam) e,
    B.iota e * (B.Y e).component (B.M e).T.transfer.val (C' t e) c
      (B.representatives J.datum J.ell J.σ Y e) = J.traced t c e Y
  vanishing : ∀ Y : J.system.Fam, HasSum (fun e => J.traced t c e Y) 0

end HeckeSystem.SimpleFamily

/-- The joint support assertions of Proposition 3.4.1 and Corollary 3.4.3,
with the intermediate trace identity before character vanishing. -/
def HeckePreliminaryStatement : Prop :=
  PreliminaryLemmas.{u,i,w,v,k} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom] {E : Type i}
    {W : Type w} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} {B : HeckeSystem Z E} {P : HeckeParameter Z K A N}
    {C' : ℝ → B.Classes} (J : B.SimpleFamily P C' L a)
    (R : HeckeRanks F K A) (D : J.Preliminary.{u,i,w,v,k} R),
    R.Below N →
    (∀ t, 0 ≤ t → B.FamilyIdentity J.datum J.ell J.σ id (D.C t) (C' t) ∧
      ∀ c, ¬ P.Occurs t c → Z.component id (D.C t) c = 0 ∧ J.OffImage t c) ∧
    (J.CharacterInputs → ∀ e : J.simple, (J.stage e).Supported ∧ (J.stage e).Exhaustive)

end Langlands.Stabilization.Global
