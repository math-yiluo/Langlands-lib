import Langlands.Stabilization.Spectral.AdelicTypeLevel

/-! # Sums of semi-finite representations locally finite in the level -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

universe v w u

/-- Enlarge the lower bound on places without changing the representation family. -/
def AdelicSpectrum.atRam {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (r : Finset (FinitePlace F)) :
    AdelicSpectrum.{v,w} D K (ram ∪ r) I where
  rep := S.rep
  irreducible := S.irreducible
  distinct := S.distinct
  infinitesimal := S.infinitesimal
  infinitesimal_spec := S.infinitesimal_spec
  spherical i V h := S.spherical i V (Finset.subset_union_left.trans h)

/-- Formal weighted sum of families on one normalized spectrum. -/
def weightedFamily {J : Type u} {I : Type w} (z : J → ℂ) (a : J → I → ℂ) (i : I) : ℂ :=
  ∑' j, z j * a j i

/-- A finite set of contributing indices at each level suffices for summing
semi-finite families, given the uniform archimedean bound. -/
def AdelicLevelSumStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w} {J : Type u}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D)
    (r : J → Finset (FinitePlace F)) (E : Finset (FinitePlace F) → Finset J)
    (z : J → ℂ) (a : J → I → ℂ),
    (∀ j, (S.atRam (r j)).IsSemiFinite N (a j)) →
    (∀ V, ram ⊆ V → ∀ j, j ∈ E V ↔ r j ⊆ V) →
    (∀ V, ram ⊆ V → ∀ j i, a j i ≠ 0 → (S.rep i).UnramifiedOff K V → r j ⊆ V) →
    (∀ T : TestTypes D.K, ∃ b : ℝ, 0 < b ∧ ∀ j i, a j i ≠ 0 →
      (S.rep i).TraceOnTypes D.infiniteCompact T → N.realSize (S.infinitesimal i) ≤ b) →
    (∀ j, S.IsSemiFinite N (a j)) ∧ S.IsSemiFinite N (weightedFamily z a) ∧
    ∀ V, ram ⊆ V →
      (∀ ν c, S.part (weightedFamily z a) V ν c =
        ∑ j ∈ E V, z j • S.part (a j) V ν c) ∧
      ∀ f : D.Test, IsUnitOff K.L V f.val →
        (∀ j ∉ E V, S.trace (a j) f = 0) ∧
        (∀ ν, S.traceAt (weightedFamily z a) ν f = ∑ j ∈ E V, z j * S.traceAt (a j) ν f) ∧
        S.trace (weightedFamily z a) f = ∑ j ∈ E V, z j * S.trace (a j) f

end Langlands.Stabilization.Spectral
