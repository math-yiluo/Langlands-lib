import Langlands.AbelianScheme.GroupScheme
import Langlands.Ngo.Support.CupScalar
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Cup products and primitive generators on proper connected groups -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- A nonzero top power of a degree-two class forces the exterior presentation.
The two projections are taken from any realization of the product over the point. -/
def GroupCupExteriorStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] [ConnectedSpace G.X.left]
    (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] (p q : Z ⟶ G.X),
    IsPullback p q (toPoint G.X) (toPoint G.X) →
    ∀ (d : ℕ), topologicalKrullDim G.X.left ≤ (d : WithBot ℕ∞) →
    ∀ L : cupGroup ℓ G.X 2, (ShiftedEnd.incl (𝟙_ (Db ℓ G.X.left)) 2 L) ^ d ≠ 0 →
    ∀ [Algebra (PadicAlgCl ℓ) (cupRing ℓ G.X)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ G.X) = cupScalar ℓ G.X →
    (∀ v : compactGroup ℓ G.X 1,
      let a := compactIncl ℓ G.X 1 v
      cupPullback ℓ (p * q) a = cupPullback ℓ p a + cupPullback ℓ q a) ∧
    Module.finrank (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) = 2 * d ∧
      ∃ e : ExteriorAlgebra (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) ≃ₐ[PadicAlgCl ℓ] cupRing ℓ G.X,
        ∀ v, e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v) = compactIncl ℓ G.X 1 v

end Langlands.Ngo.Support
