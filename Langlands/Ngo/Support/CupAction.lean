import Langlands.Ngo.Support.CupGrading
import Langlands.GroupScheme.SchemeActionRationalPoints
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-! # Coefficients of pullback by an action of a proper group -/

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.GroupScheme

universe u v

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- Given a primitive exterior presentation on a proper group, the Künneth
coefficients of action pullback have complementary degree, and composition
with a singleton operator inserts its index up to sign when absent. -/
def CupActionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom]
    (U : Over (Spec (.of K))) [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [IsSeparated U.hom] (f g : U ⟶ G.X), IsPullback f g (toPoint G.X) (toPoint G.X) →
    (∀ v : compactGroup ℓ G.X 1,
      let a := compactIncl ℓ G.X 1 v
      cupPullback ℓ (f * g) a = cupPullback ℓ f a + cupPullback ℓ g a) →
    ∀ (X Z : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [IsSeparated X.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
      (p : Z ⟶ G.X) (q : Z ⟶ X), IsPullback p q (toPoint G.X) (toPoint X) →
    ∀ (a : SchemeAction G X) [Algebra (PadicAlgCl ℓ) (cupRing ℓ G.X)]
      [Algebra (PadicAlgCl ℓ) (cupRing ℓ X)] [Algebra (PadicAlgCl ℓ) (cupRing ℓ Z)],
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ G.X) = cupScalar ℓ G.X →
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ X) = cupScalar ℓ X →
      algebraMap (PadicAlgCl ℓ) (cupRing ℓ Z) = cupScalar ℓ Z →
    ∀ e : ExteriorAlgebra (PadicAlgCl ℓ) (compactGroup ℓ G.X 1) ≃ₐ[PadicAlgCl ℓ] cupRing ℓ G.X,
      (∀ v, e (ExteriorAlgebra.ι (PadicAlgCl ℓ) v) = compactIncl ℓ G.X 1 v) →
    ∀ (I : Type v) [LinearOrder I] [Fintype I] (b : Module.Basis I (PadicAlgCl ℓ) (compactGroup ℓ G.X 1)),
      ∃ κ : cupRing ℓ Z ≃ₗ[PadicAlgCl ℓ] (Finset I → cupRing ℓ X),
        let D := fun (s : Finset I) (x : cupRing ℓ X) => κ (cupPullback ℓ (a.act p q) x) s
        (∀ z, z = ∑ s, cupPullback ℓ p (e (b.ExteriorAlgebra s)) * cupPullback ℓ q (κ z s)) ∧
        (∀ x, D ∅ x = x) ∧ (∀ i j x, D {i} (D {j} x) + D {j} (D {i} x) = 0) ∧
        (∀ (i : I) (s : Finset I), i ∉ s → ∃ u : ℤˣ,
          ∀ x, D s (D {i} x) = u • D (insert i s) x) ∧
        ∀ H, IsCupGrading ℓ X H → ∀ n x, x ∈ H n → ∀ s, D s x ∈ H (n - s.card)

end Langlands.Ngo.Support
