import Langlands.Ngo.Support.CupTrace

/-! # The compact homology complex over a point -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.Ngo.Counting

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (d : ℕ)

/-- The compact direct image of the Tate source `(d)[2d]`. -/
def fiberHomologyComplex : Db ℓ (point K).left :=
  (boundedConstructibleLowerShriek ℓ (toPoint X)).obj
    (boundedConstructibleTateTwist ℓ X d (2 * d))

/-- Degree `-i` of the homology complex, using the shifted unit on the point. -/
def fiberHomology (i : ℤ) := (gradedHom ℓ K i).obj (fiberHomologyComplex ℓ X d).obj

/-- The comparison from a trivialization, with both shift comparisons displayed. -/
def fiberHomologyIso (t : CupTateIso ℓ X d (2 * d)) :
    (fiberHomologyComplex ℓ X d).obj ≅ (compactUnit ℓ X).obj⟦(2 * (d : ℤ))⟧ :=
  let F := boundedConstructibleLowerShriek ℓ (toPoint X)
  let U := (ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι
  U.mapIso (F.mapIso t ≪≫ (F.commShiftIso (2 * (d : ℤ))).app (𝟙_ _)) ≪≫
    (U.commShiftIso (2 * (d : ℤ))).app (compactUnit ℓ X)

/-- A compact class represents a homology class by shifting the map by `2d`
and undoing the comparison on the target. -/
def IsFiberHomologyEquiv (t : CupTateIso ℓ X d (2 * d)) (i : ℤ)
    (e : compactGroup ℓ X (2 * d - i) ≃ₗ[PadicAlgCl ℓ] fiberHomology ℓ X d i) : Prop :=
  ∀ x, gradedHomHom ℓ K (e x) =
    (shiftFunctorAdd' (DerivedCategory (PointMod ℓ K)) (-(2 * d - i)) (2 * d) i
      (by omega)).hom.app (𝟙_ _) ≫
    (gradedHomHom ℓ K x) ⟦(2 * (d : ℤ))⟧' ≫ (fiberHomologyIso ℓ X d t).inv

/-- Tate trivializations exist over separably closed fields and yield an explicit
linear identification with the compact groups in the corresponding degrees. -/
def FiberHomologyStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X : Over (Spec (.of K))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (d : ℕ),
    (∀ n, Nonempty (CupTateIso ℓ X d n)) ∧
    (∀ t : CupTateIso ℓ X d (2 * d), ∀ i, ∃! e, IsFiberHomologyEquiv ℓ X d t i e) ∧
    (∀ i, FiniteDimensional (PadicAlgCl ℓ) (fiberHomology ℓ X d i)) ∧
    ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (fiberHomology ℓ X d i)

end Langlands.Ngo.Support
