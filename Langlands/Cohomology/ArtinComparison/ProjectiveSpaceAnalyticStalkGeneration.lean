import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotient
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.AlgebraicGeometry.TwistInvertibleOverBase.Basic

/-! # Generation at a stalk by sections of a twist on complex projective space -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Ample Stacks.AmpleProjectiveImmersion

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint

/-- The direct sum of `r` copies of the algebraic hyperplane twist `𝒪(d)` on `ℙⁿ_ℂ`. -/
abbrev complexProjectiveTwistSum (n : ℕ) (d : ℤ) (r : ℕ) : (P n).left.Modules :=
  ∐ (fun _ : Fin r ↦
    (tensorPowModule (projectiveSpaceOver n complexBasePoint.left)
      (projectiveSpaceTwistingSheaf n complexBasePoint.left) d :
      SheafOfModules (P n).left.ringCatSheaf))

/-- At each point of complex projective space, finitely many global sections of a sufficiently
positive twist of a coherent analytic sheaf generate its stalk. In the untwisted form used here,
the sections give a morphism from the analytification of finitely many copies of one negative
algebraic twist, and only its map on the specified stalk is required to be surjective. -/
def ProjectiveSpaceAnalyticStalkGenerationStatement : Prop :=
  ∀ (n : ℕ) (F : SheafOfModules.{0} (complexHolomorphicRings (P n))), F.IsCoherent →
    ∀ x : complexPoints (P n), ∃ (m r : ℕ)
      (p : (complexModuleAnalytification (P n)).obj (complexProjectiveTwistSum n (-(m : ℤ)) r) ⟶
        F), Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings (P n)) x p).hom

end Langlands.Cohomology.ArtinComparison
