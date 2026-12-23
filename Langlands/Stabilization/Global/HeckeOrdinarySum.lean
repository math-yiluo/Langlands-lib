import Langlands.Stabilization.Global.HeckeDictionary
import Langlands.Stabilization.Global.HeckeSize
import Langlands.Stabilization.Global.HeckeProper

/-! # Stable subtraction in the ordinary specialization -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Ordinary.Spectral
open DiscreteInduction

namespace Langlands.Stabilization.Global
open Spectral HeckeSpectrum

universe r u v w z

namespace HeckeRegroup

/-- The summation and spectral transfer inputs, in common universes at
successive steps of the proper induction. -/
structure Laws : Prop where
  regroup : HeckeRegroupStatement.{v,w}
  size : HeckeSizeStatement.{v,w,v,w,z}
  unit : AdelicUnitSumStatement.{v,w}
  finite : AdelicLevelSumStatement.{v,w,0}
  level : AdelicLevelSumStatement.{v,w,z}
  transfer : AdelicTransferRealizationStatement.{v,w,v,w}
  decompose : AdelicDiscreteDecompositionStatement.{v,w,v,w,z}

/-- Keep the spectrum, coefficients, norms and test together so that a
source of one transfer can be identified with the next subtraction. -/
structure Evaluation (F : Type) [Field F] [NumberField F] where
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine G.X.left]
  [finiteType : LocallyOfFiniteType G.X.hom]
  twist : AdelicTwist F G
  levels : AdelicLevels F G
  places : Finset (FinitePlace F)
  index : Type w
  spectrum : AdelicSpectrum.{v,w} twist levels places index
  norms : AdelicSpectralNorms twist
  coeff : index → ℂ
  test : twist.Test

attribute [instance] Evaluation.affine Evaluation.finiteType

variable {F : Type} [Field F] [NumberField F]

def Evaluation.atSize (E : Evaluation.{v,w} F) (t : ℝ) :=
  piece E.spectrum E.norms E.coeff t E.test

def Evaluation.total (E : Evaluation.{v,w} F) := E.spectrum.trace E.coeff E.test

def sourceTest {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} T K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v,w,z} S) (j : B.J)
    (g : (B.source j).twist.Test) : Evaluation.{v,w} F :=
  let P := B.source j
  ⟨P.H, P.twist, P.levels, P.places, P.index, P.spectrum,
    P.norms, P.stable, g⟩

end HeckeRegroup

open HeckeRegroup

namespace HeckeDiagram
variable {F : Type} [Field F] [NumberField F] {Index : Type u} {A : Diagram.{r,u} F Index}

/-- One quasisplit comparison, on corresponding tests at admissible levels.
The two lists of proper classes are compared only where active. -/
structure OrdinaryStep (D : HeckeDiagram A) (i : Index) where
  quasi : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
  [finiteType : LocallyOfFiniteType (D.X i).G.X.hom]
  [affineHom : IsAffineHom (D.X i).G.X.hom]
  twist : AdelicTwist F (D.X i).G
  levels : AdelicLevels F (D.X i).G
  ram : Finset (FinitePlace F)
  index : Type w
  spectrum : AdelicSpectrum.{v,w} twist levels ram index
  norms : AdelicSpectralNorms twist
  d : index → ℂ
  finite : spectrum.IsSemiFinite norms d
  stability : twist.Stability
  B : AdelicEndoscopicFamily.{v,w,v,w,z} spectrum
  proper : B.Exhausts true
  inputs : B.Inputs norms
  sizes : PreservesSize B norms
  V : Finset (FinitePlace F)
  good : ram ⊆ V
  φ : twist.Test
  unit : IsUnitOff levels.L V φ.val
  g : Tests B
  matching : Matching B V φ g
  W : Finset (FinitePlace F)
  contains : (D.X i).V ⊆ W
  f : (D.X i).Level W
  h : (D.proper i).Tests
  ordinaryMatch : (D.proper i).Matching W f h
  classes : ↥(B.E V) ≃ ↥(D.active i W)
  weight : ∀ j, B.weight j.val = (D.proper i).iota (classes j).val
  dictionary : ∀ t, 0 ≤ t →
    Nonempty ((D.C i).Dictionary spectrum norms d t (includeLevel f) φ)

variable {D : HeckeDiagram A} {i : Index} (P : OrdinaryStep.{r,u,v,w,z} D i)

def OrdinaryStep.evaluation : Evaluation.{v,w} F :=
  letI := P.finiteType
  ⟨(D.X i).G, P.twist, P.levels, P.ram, P.index,
    P.spectrum, P.norms, P.B.stableCoefficients P.stability P.d, P.φ⟩

def OrdinaryStep.stable : ℂ :=
  letI := P.finiteType
  P.B.stableDiscrete P.stability (P.spectrum.trace P.d) P.φ

/-- Every active source uses precisely the stable coefficients and the
test at the next step, before any equality of trace values is deduced. -/
inductive Aligned (D : HeckeDiagram A) :
    ∀ i, (D.X i).D.space → Evaluation.{v,w} F → Prop where
  | step {i : Index} (P : OrdinaryStep.{r,u,v,w,z} D i)
      (children : letI := P.finiteType
        ∀ j : P.B.E P.V, Aligned D (A.next i (P.classes j).val)
        (P.h (P.classes j).val) (sourceTest P.B j.val (P.g j.val))) :
      Aligned D i (includeLevel P.f) P.evaluation

end HeckeDiagram

/-- Equality at each radius, and the sum over the radii in MW X.5.8. -/
def HeckeOrdinarySumStatement : Prop :=
  Laws.{v,w,z} → HeckeComponentStatement.{r} → HeckeProperStatement.{r,u} →
  HeckeDictionaryStatement.{r,v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Index : Type u} {A : Diagram.{r,u} F Index}
    (D : HeckeDiagram A), D.Inputs →
    (∀ i f E, HeckeDiagram.Aligned.{r,u,v,w,z} D i f E →
      (∀ t, 0 ≤ t → D.residual i t f = E.atSize t) ∧
      HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual i t.val f) E.total) ∧
    ∀ i (P : HeckeDiagram.OrdinaryStep.{r,u,v,w,z} D i),
      HeckeDiagram.Aligned.{r,u,v,w,z} D i (includeLevel P.f) P.evaluation →
      P.evaluation.total = P.stable ∧
      HasSum (fun t : {t : ℝ // 0 ≤ t} => D.residual i t.val (includeLevel P.f)) P.stable

end Langlands.Stabilization.Global
