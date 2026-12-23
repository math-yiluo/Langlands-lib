import Langlands.Stabilization.Spectral.AdelicUnitSum
import Langlands.Stabilization.Spectral.AdelicLevelSum

/-! # The radius decomposition of a semi-finite adelic trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open Spectral

universe v w

namespace HeckeRegroup

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- The radius fibre in the Harish-Chandra parametrization. -/
abbrev Shell (N : AdelicSpectralNorms D) (t : ℝ) :=
  {ν : CanonicalInfinitesimalCharacter F G D.smooth // N.imaginarySize ν = t}

/-- Group the traces on infinitesimal characters before summing over radii. -/
def piece (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)
    (a : I → ℂ) (t : ℝ) (f : D.Test) : ℂ :=
  ∑' ν : Shell N t, S.traceAt a ν.val f

end HeckeRegroup

open HeckeRegroup

/-- The fixed-radius grouping of the pair expansion, its absolute convergence
in the indicated order, and compatibility with stable subtraction. -/
def HeckeRegroupStatement : Prop :=
  AdelicUnitSumStatement.{v,w} → AdelicLevelSumStatement.{v,w,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)
    (a : I → ℂ), S.IsSemiFinite N a → ∀ f : D.Test,
    (∀ ν, 0 ≤ N.imaginarySize ν) ∧
    HasSum (fun t : {t : ℝ // 0 ≤ t} => piece S N a t.val f) (S.trace a f) ∧
    ∀ t : ℝ, Summable (fun ν : Shell N t => ‖S.traceAt a ν.val f‖) ∧
      (∀ V, ram ⊆ V → IsUnitOff K.L V f.val →
        (∀ ν : Shell N t, HasSum (fun c => S.trace (S.part a V ν.val c) f)
          (S.traceAt a ν.val f)) ∧
        HasSum (fun ν : Shell N t => ∑' c, S.trace (S.part a V ν.val c) f)
          (piece S N a t f)) ∧
      ∀ b : I → ℂ, S.IsSemiFinite N b →
        piece S N (a - b) t f = piece S N a t f - piece S N b t f

end Langlands.Stabilization.Global
