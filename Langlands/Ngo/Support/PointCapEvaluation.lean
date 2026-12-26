import Langlands.Ngo.Support.CapStalkComparison
import Langlands.Ngo.Support.ProperCup

/-! # Evaluating a degree minus one operator on a proper fibre -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse Langlands.Ngo.Counting

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Write a cup class as a morphism into the compact direct image,
with the opposite shift on the source. -/
def properCupClass (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [IsProper X.hom] (m : ℤ) (x : cupGroup ℓ X m) :
    (𝟙_ (Db ℓ (point K).left)) ⟦-m⟧ ⟶ compactUnit ℓ X := by
  letI : IsProper (toPoint X).left := by rw [toPoint_left]; infer_instance
  exact (boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ (toPoint X)).homEquiv _ _
    ((cupSource ℓ X m).hom ≫ cupShift ℓ X m x)

/-- The point operator evaluated on a proper class is computed by shifting
its compact adjoint once and composing with the map out of the shifted source. -/
def PointCapEvaluationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K))) [IsProper X.hom]
    (u : (compactUnit ℓ X) ⟦(1 : ℤ)⟧ ⟶ compactUnit ℓ X)
    (m : ℤ) (x : cupGroup ℓ X m) (y : cupGroup ℓ X (m - 1)),
    let C := Db ℓ (point K).left
    let f := (shiftEquiv C (1 : ℤ)).toAdjunction.homEquiv _ _ u
    pointCapMap ℓ K f m (properCupEquiv ℓ X m x) = properCupEquiv ℓ X (m - 1) y ↔
      (shiftFunctorAdd' C (-m) 1 (-(m - 1)) (by omega)).hom.app (𝟙_ _) ≫
        (properCupClass ℓ X m x) ⟦(1 : ℤ)⟧' ≫ u = properCupClass ℓ X (m - 1) y

end Langlands.Ngo.Support
