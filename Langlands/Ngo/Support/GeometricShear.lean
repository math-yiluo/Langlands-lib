import Langlands.Ngo.Support.KunnethTranspose
import Langlands.Ngo.Support.ProductShear
import Langlands.Ngo.Support.ActionIntegral

/-! # Comparing the geometric action with the proper product shear -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 450000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- The action on the pulled-back direct image induces the product shear
for every common identification of Tate sources on the product. -/
def GeometricShearStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q m : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S) [IsProper f.left]
    [IsProper g.left] (sq : IsPullback p q g f) (sa : IsPullback p m g f) (d : ℕ),
    let A := relativeCompact ℓ f
    let H := relativeHomology ℓ g d
    let W := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj A
    ∀ a : W ⟶ W, IsGeometricAction ℓ sq sa a →
      ∃ e : H ⊗ A ≅ H ⊗ A,
        e.hom = projectedEnd ℓ g (boundedConstructibleTateTwist ℓ G d (2 * d)) a ∧
        IsProductShear ℓ sq sa d e

end Langlands.Ngo.Support
