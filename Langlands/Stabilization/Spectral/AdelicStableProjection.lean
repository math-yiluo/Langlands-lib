import Langlands.Stabilization.Spectral.StableParts
import Langlands.Stabilization.Spectral.AdelicUnitSum

/-! # Stable projection at a level without common ramification -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete Shimura Shimura.LevelHecke AdelicTwist.Stability

universe v w

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {ram : Finset (FinitePlace F)} {I : Type w}

/-- Left invariance under the outside level, allowing nonunit spherical factors. -/
def LeftSpherical (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (g : D.Test) : Prop :=
  ∀ x ∈ CanonicalSelectedTrace.outside (G := G) K.L V, ∀ y, g.val (x * y) = g.val y

/-- Insert the outside Hecke function into a product while retaining its
displayed factors in the trace span. The output is left spherical. -/
def AdelicSpectrum.SphericalInsertion (S : AdelicSpectrum.{v,w} D K ram I)
    (V : Finset (FinitePlace F)) : Prop :=
  ∀ h (f : D.Test), Decomposed K V h f →
    ∀ b : LevelHeckeAlgebra ℂ (K.away V).subgroup, ∃ g : D.Test,
      LeftSpherical K V g ∧
      S.values g ∈ S.valueSpan {t | ∃ W, V ⊆ W ∧ ∃ k, Decomposed K W k t ∧
        ∀ u ∈ places V, k u = h u} ∧
      ∀ (i : I) (c : K.Character V), (S.rep i).HasSphericalLabel K V c →
        (S.rep i).integrated g = c b • (S.rep i).integrated f

/-- Stable separation at every admissible level of a semi-finite combination,
including stability of the label projections used in X.5.8. -/
def AdelicStableProjectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (A : D.Stability) (N : AdelicSpectralNorms D)
    (a : I → ℂ) (V : Finset (FinitePlace F)), ram ⊆ V →
    (∀ h (f : D.Test), Decomposed K V h f → IsUnitOff K.L V f.val) ∧
    (∀ f : D.Test, LeftSpherical K V f → ∀ i, (S.rep i).integrated f ≠ 0 →
      (S.rep i).UnramifiedOff K V) ∧
    (∀ rows, A.DetectedBy K rows → S.RowPeaks N rows → S.SphericalInsertion V →
      S.IsStableSemiFinite A N a → ∀ ν c, A.StableAt K V (S.trace (S.part a V ν c))) ∧
    (S.IsSemiFinite N a → (∀ ν c, A.StableAt K V (S.trace (S.part a V ν c))) →
      A.StableAt K V (S.trace a))

end Langlands.Stabilization.Spectral
