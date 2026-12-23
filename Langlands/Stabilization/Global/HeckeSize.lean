import Langlands.Stabilization.Global.HeckeRegroup
import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition

/-! # Taking a radius in the endoscopic trace identity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral HeckeRegroup

universe v w v' w' u

namespace HeckeRegroup
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)

abbrev Tests := ∀ j, (B.source j).twist.Test

def Matching (V : Finset (FinitePlace F)) (f : D.Test) (g : Tests B) : Prop :=
  ∀ j ∈ B.E V, (B.source j).tests.IsMatch V f (g j)

/-- Compatibility of the norms on the infinitesimal characters that occur.
The map `dest` includes the normalization of the infinitesimal transfer. -/
def PreservesSize (N : AdelicSpectralNorms D) : Prop :=
  ∀ j, let P := B.source j
    ∀ ν, (∃ i, P.stable i ≠ 0 ∧ P.spectrum.infinitesimal i = ν) →
      N.imaginarySize (P.rows.dest ν) = P.norms.imaginarySize ν

def value (j : B.J) (t : ℝ) (g : (B.source j).twist.Test) : ℂ :=
  let P := B.source j
  piece P.spectrum P.norms P.stable t g

def endoscopic (V : Finset (FinitePlace F)) (t : ℝ) (g : Tests B) : ℂ :=
  ∑ j ∈ B.E V, B.weight j * value B j t (g j)

/-- The spectral identity at a pair, in normalized coefficients.
This includes the zero identity away from contributing characters. -/
def AtPairs (d : I → ℂ) (V : Finset (FinitePlace F)) : Prop :=
  ∀ ν c, S.part d V ν c = B.atPair V ν c

end HeckeRegroup

/-- Transfer, full comparison, and proper subtraction on a radius. -/
def HeckeSizeStatement : Prop :=
  HeckeRegroupStatement.{v,w} → HeckeRegroupStatement.{v',w'} →
  AdelicUnitSumStatement.{v,w} → AdelicUnitSumStatement.{v',w'} →
  AdelicLevelSumStatement.{v,w,0} → AdelicLevelSumStatement.{v',w',0} →
  AdelicLevelSumStatement.{v,w,u} →
  AdelicTransferRealizationStatement.{v,w,v',w'} →
  AdelicDiscreteDecompositionStatement.{v,w,v',w',u} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
    (B : AdelicEndoscopicFamily.{v,w,v',w',u} S) (N : AdelicSpectralNorms D),
    B.Inputs N → PreservesSize B N → ∀ V, ram ⊆ V → ∀ f : D.Test,
    IsUnitOff K.L V f.val → ∀ g, Matching B V f g → ∀ t : ℝ,
    (∀ j ∈ B.E V, piece S N (B.source j).rows.total t f = value B j t (g j)) ∧
    piece S N B.coefficients t f = endoscopic B V t g ∧
    ∀ d : I → ℂ, S.IsSemiFinite N d →
      (AtPairs B d V → piece S N d t f = endoscopic B V t g) ∧
      ∀ A : D.Stability, piece S N (B.stableCoefficients A d) t f =
        piece S N d t f - endoscopic B V t g

end Langlands.Stabilization.Global
