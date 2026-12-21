import Langlands.Geometry.Perverse.AffineUpper
import Langlands.Geometry.Perverse.OpenRestriction

/-! # Affine open immersions and the middle perverse heart -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- The heart consequence of BBD, Corollaire 4.1.3 for an affine open immersion.
Both direct image and extension by zero take perverse sheaves to perverse sheaves. -/
def AffineOpenHeartStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X U : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    (j : U ⟶ X) [IsOpenImmersion j.left] [IsAffineHom j.left] (h : PushStable ℓ j.left)
    (e : OpenExtensionStable ℓ j.left) (K : Heart ℓ U.left),
    heart ℓ X.left ((push ℓ j.left h).obj K.obj) ∧
      heart ℓ X.left ((extendByZero ℓ j.left e).obj K.obj)

end Langlands.Geometry.Perverse
