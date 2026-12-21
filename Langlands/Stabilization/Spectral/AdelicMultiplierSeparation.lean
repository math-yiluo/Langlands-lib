import Langlands.Stabilization.Spectral.AdelicDecomposition

/-! # Separating infinitesimal and outside Hecke characters by test operators -/

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete Shimura Shimura.LevelHecke

universe v w

namespace AdelicSpectrum

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

/-- The prescribed multiplier is realized on a set of adelic tests at the
level of the individual integrated operators, before taking twisted traces. -/
def AdmitsMultiplier (E : Set D.Test) (m : InfChar → ℂ) : Prop :=
  ∀ f ∈ E, ∃ g ∈ E, ∀ i, (S.rep i).integrated g =
    m (S.infinitesimal i) • (S.rep i).integrated f

/-- Test-set stability under outside Hecke operators in level-volume-one
normalization, for components with the indicated outside character. -/
def AdmitsOutsideHecke (E : Set D.Test) (V : Finset (FinitePlace F)) : Prop :=
  ∀ (f : D.Test), f ∈ E → ∀ b : LevelHeckeAlgebra ℂ (K.away V).subgroup,
    ∃ g ∈ E, ∀ (i : I) (c : K.Character V), (S.rep i).HasSphericalLabel K V c →
      (S.rep i).integrated g = c b • (S.rep i).integrated f

/-- The separating multiplier input on real-bounded Hermitian characters. -/
def AdmitsPeaks [IsAffineHom G.X.hom] (N : AdelicSpectralNorms D)
    (E : Set D.Test) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ν : InfChar, D.IsHermitian ν → N.realSize ν ≤ R →
    ∃ m : InfChar → ℂ, S.AdmitsMultiplier E m ∧ m ν = 1 ∧
      ∀ ξ : InfChar, D.IsHermitian ξ → N.realSize ξ ≤ R → ξ ≠ ν → ‖m ξ‖ < 1

end AdelicSpectrum

/-- The two vanishing conclusions of MW X.5.4 on test sets admitting
separating multipliers, with the additional outside action in part (ii). -/
def AdelicMultiplierSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (a : I → ℂ),
    S.IsSemiFinite N a → ∀ E : Set D.Test,
    (∀ f ∈ E, ∃ T : TestTypes (K.full D), T.Contains (K.full D).subtype f.val) →
    (∀ f ∈ E, ∃ T : TestTypes D.K, T.Contains D.infiniteCompact f.val) →
    S.AdmitsPeaks N E → (∀ f ∈ E, S.trace a f = 0) →
    (∀ f ∈ E, ∀ ν, S.traceAt a ν f = 0) ∧
    ∀ V : Finset (FinitePlace F), ram ⊆ V → S.UnramifiedOff a V →
      S.AdmitsOutsideHecke E V → ∀ f ∈ E, ∀ ν c, S.trace (S.part a V ν c) f = 0

end Langlands.Stabilization.Spectral
