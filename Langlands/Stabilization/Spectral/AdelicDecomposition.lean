import Langlands.Stabilization.Spectral.AdelicSemiFinite

/-! # The decomposition of a semi-finite representation by its two labels -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete

universe v w

/-- Decomposition in formal coefficients and on traces, in the order of X.5.3.
At fixed infinite character the trace decomposition has finite support. -/
def AdelicDecompositionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (a : I → ℂ),
    S.IsSemiFinite N a → ∀ V : Finset (FinitePlace F), ram ⊆ V → S.UnramifiedOff a V →
    HasSum (S.infinitesimalPart a) a ∧
    (∀ ν, S.IsSemiFinite N (S.infinitesimalPart a ν) ∧
      HasSum (S.part a V ν) (S.infinitesimalPart a ν) ∧
      ∀ c, S.IsSemiFinite N (S.part a V ν c)) ∧
    ∀ (T : TestTypes (K.full D)) (f : D.Test), T.Contains (K.full D).subtype f.val →
      HasSum (fun ν => S.trace (S.infinitesimalPart a ν) f) (S.trace a f) ∧
      ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth,
        HasSum (fun i => S.typePart a ν T i * (S.rep i).character f) (S.traceAt a ν f) ∧
        (Function.support (fun c => S.trace (S.part a V ν c) f)).Finite ∧
        HasSum (fun c => S.trace (S.part a V ν c) f) (S.traceAt a ν f)

end Langlands.Stabilization.Spectral
