import Langlands.Stabilization.Global.Hecke

/-! # Uniform finite levels for the adelic Hecke module -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

namespace Langlands.Stabilization.Global

/-- Outside a sufficiently large finite set the prescribed levels are contained in
`Kf`. This condition only concerns the level family, independently of the tests. -/
def HeckeData.CompatibleLevels {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] (D : HeckeData F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))) : Prop :=
  ∃ S₀ : Finset (FinitePlace F), ∀ k ∈ outside (G := G) L S₀, finite F G k ∈ D.Kf

/-- The level spaces increase to the whole Hecke module, uniformly on each
Hecke bound, and exhaust each locally symmetric subspace as well. -/
def HeckeLevelsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] (D : HeckeData F G)
    (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))),
    D.CompatibleLevels L →
      Monotone (D.atLevel L) ∧
      (∀ (b : D.Bound) (V : Finset (FinitePlace F)), ∃ S : Finset (FinitePlace F), V ⊆ S ∧
        ∀ T : Finset (FinitePlace F), S ⊆ T →
          (∀ k ∈ outside (G := G) L T, finite F G k ∈ b.level) ∧
          ∀ f ∈ D.space, D.HasBound b f → f ∈ D.atLevel L T) ∧
      (⨆ S, D.atLevel L S) = D.space ∧
      (∀ σ : HeckeData.Symmetries F G, (⨆ S, D.atLevel L S ⊓ D.symmetric σ) = D.symmetric σ) ∧
      D.symmetric (fun _ => .refl _) = D.space

end Langlands.Stabilization.Global
