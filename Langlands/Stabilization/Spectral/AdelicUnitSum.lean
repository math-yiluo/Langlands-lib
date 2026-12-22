import Langlands.Stabilization.Spectral.AdelicSemiFinite
import Langlands.Stabilization.Spectral.AdelicUnitTest

/-! # The trace sum at a test with outside units -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete

universe v w

/-- The spherical decomposition on tests holds without a uniform ramification
bound on the constituents. It applies at every sufficiently large level. -/
def AdelicUnitSumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (a : I → ℂ),
    S.IsSemiFinite N a → ∀ f : D.Test,
    (∀ᶠ V in atTop, ram ⊆ V ∧ IsUnitOff K.L V f.val) ∧
    ∀ V, ram ⊆ V → IsUnitOff K.L V f.val →
      (∀ i, (S.rep i).integrated f ≠ 0 → (S.rep i).UnramifiedOff K V) ∧
      (∀ ν, (Function.support (fun c => S.trace (S.part a V ν c) f)).Finite ∧
        HasSum (fun c => S.trace (S.part a V ν c) f) (S.traceAt a ν f)) ∧
      Summable (fun ν => ‖∑' c, S.trace (S.part a V ν c) f‖) ∧
      HasSum (fun ν => ∑' c, S.trace (S.part a V ν c) f) (S.trace a f)

end Langlands.Stabilization.Spectral
