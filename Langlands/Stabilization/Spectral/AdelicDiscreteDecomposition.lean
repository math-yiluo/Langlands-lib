import Langlands.Stabilization.Spectral.AdelicStableDiscrete
import Langlands.Stabilization.Spectral.AdelicUnitSum

/-! # Decomposition of the stable discrete subtraction -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w v' w' u

/-- Level reduction and spectral projection for a sum of transferred discrete
traces, followed by X.5.8 (2) for the proper family in the inner case. -/
def AdelicDiscreteDecompositionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (N : AdelicSpectralNorms D), B.Inputs N →
    S.IsSemiFinite N B.coefficients ∧ S.trace B.coefficients = B.distribution ∧
    (∀ V, ram ⊆ V →
      (∀ ν c, S.part B.coefficients V ν c = B.atPair V ν c) ∧
      ∀ f : D.Test, IsUnitOff K.L V f.val →
        HasSum (fun j => B.weight j * (B.source j).tests.transfer (B.source j).stable f)
          (∑ j ∈ B.E V, B.weight j * (B.source j).tests.transfer (B.source j).stable f) ∧
        ∀ j ∈ B.E V, let P := B.source j
          (∃ g, P.tests.IsMatch V f g) ∧
          ∀ g, P.tests.IsMatch V f g → P.tests.transfer P.stable f = P.spectrum.trace P.stable g) ∧
    ∀ (A : D.Stability) (d : I → ℂ) (disc : D.Test → ℂ), B.Exhausts true →
      S.IsSemiFinite N d → S.trace d = disc →
      let b := B.stableCoefficients A d
      S.IsSemiFinite N b ∧ S.trace b = B.stableDiscrete A disc ∧
      ∀ V, ram ⊆ V →
        (∀ ν c, S.part b V ν c = S.part d V ν c - B.atPair V ν c) ∧
        ∀ f : D.Test, IsUnitOff K.L V f.val →
          (∀ ν, (Function.support (fun c => S.trace (S.part b V ν c) f)).Finite ∧
            HasSum (fun c => S.trace (S.part b V ν c) f) (S.traceAt b ν f)) ∧
          Summable (fun ν => ‖∑' c, S.trace (S.part b V ν c) f‖) ∧
          HasSum (fun ν => ∑' c, S.trace (S.part b V ν c) f) (B.stableDiscrete A disc f)

end Langlands.Stabilization.Spectral
