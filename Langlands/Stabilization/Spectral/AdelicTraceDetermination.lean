import Langlands.Stabilization.Spectral.AdelicMultiplierSeparation
import Langlands.Stabilization.Spectral.AdelicUnitTest

/-! # Determination of semi-finite combinations by tests with omitted units -/

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Langlands.Global

universe v w

/-- Equality on all tests with the omitted unit at every sufficiently
large set of places. -/
def AgreeOnUnitTests {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}
    (K : AdelicLevels F G) (u v : D.Test → ℂ) : Prop :=
  ∀ᶠ V : Finset (FinitePlace F) in atTop,
    ∀ f : D.Test, IsUnitOff K.L V f.val → u f = v f

/-- Character determination at each fixed label and, with separating
multipliers on the full test space, for the whole semi-finite combination. -/
def AdelicTraceDeterminationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (a b : I → ℂ),
    S.IsSemiFinite N a → S.IsSemiFinite N b →
    (∀ ν, AgreeOnUnitTests K (S.traceAt a ν) (S.traceAt b ν) ↔
      S.infinitesimalPart a ν = S.infinitesimalPart b ν) ∧
    (∀ V ν c, AgreeOnUnitTests K (S.trace (S.part a V ν c)) (S.trace (S.part b V ν c)) ↔
      S.part a V ν c = S.part b V ν c) ∧
    (S.AdmitsPeaks N Set.univ → (AgreeOnUnitTests K (S.trace a) (S.trace b) ↔ a = b))

end Langlands.Stabilization.Spectral
