import Langlands.AlgebraicGeometry.NormalCrossingsComplement
import Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne

/-! # Riemann existence through normal crossings compactifications

`NormalCrossingsComplementRiemannExistenceStatement` is the essential surjectivity half of the
Riemann existence theorem (SGA 1, Exposé XII, Théorème 5.1) for complements of strict normal
crossings divisors in smooth proper complex schemes, the situation treated in step c) of its
proof. `affineRiemannExistence_of_normalCrossings` derives `AffineRiemannExistenceStatement`
from it and `SmoothAffineNormalCrossingsCompactificationStatement`. This file states
`NormalCrossingsComplementRiemannExistenceStatement` and does not prove it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry (IsStrictNormalCrossingsComplement
  SmoothAffineNormalCrossingsCompactificationStatement)

namespace Langlands.Cohomology.ArtinComparison

/-- Riemann existence for complements of strict normal crossings divisors: let `R` be a smooth
proper scheme over `ℂ` and `j : X ⟶ R` an open immersion whose image is the complement of a
strict normal crossings divisor. Then every surjective covering map `π : T ⟶ X(ℂ)` with finite
fibres is isomorphic over `X(ℂ)` to the complex points of a finite étale `X`-scheme, with its
map to `X(ℂ)` given by `classicalSiteMap`. -/
def NormalCrossingsComplementRiemannExistenceStatement : Prop :=
  ∀ (X R : Over (Spec (.of ℂ))) [Smooth X.hom] [Smooth R.hom] [IsProper R.hom] (j : X ⟶ R),
    IsStrictNormalCrossingsComplement j →
    ∀ (T : TopCat) (π : T ⟶ complexPoints X),
      IsCoveringMap π → Function.Surjective π → (∀ x, Finite {t : T // π t = x}) →
        ∃ (U : X.left.Etale) (_ : IsFinite U.hom) (e : ((classicalSiteMap X).obj U).left ≅ T),
          e.hom ≫ π = ((classicalSiteMap X).obj U).hom

/-- Riemann existence for smooth affine complex schemes follows from the existence of smooth
proper compactifications with strict normal crossings boundary and Riemann existence for the
complements of strict normal crossings divisors. -/
theorem affineRiemannExistence_of_normalCrossings
    (hA : SmoothAffineNormalCrossingsCompactificationStatement)
    (hB : NormalCrossingsComplementRiemannExistenceStatement) :
    AffineRiemannExistenceStatement := by
  intro X _ _ T π hπ hs hf
  obtain ⟨R, _, _, j, hj⟩ := hA X
  exact hB X R j hj T π hπ hs hf

end Langlands.Cohomology.ArtinComparison
