import Langlands.Stabilization.Geometric.Descent.GeometricLift
import Langlands.GroupScheme.GeometricConjugacyInjection

/-! # Uniqueness of geometric lifts of a tuple of conjugacy classes -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Langlands.Global Langlands.Galois

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

/-- The algebraic closure of a completion is a nonzero algebra. -/
instance localClosure_nontrivial (F : Type u) [Field F] [NumberField F] (v : Place F) :
    Nontrivial (localClosure F v) := by
  cases v <;> exact inferInstanceAs (Nontrivial (AlgebraicClosure _))

/-- Extension of coefficients from an algebraically closed field to a nonzero
algebra is injective on conjugacy classes, and a geometric class is determined
by its localization at any single place of a nonempty set of places. -/
theorem geometricLift : GeometricLiftStatement.{u} := by
  refine ⟨fun k _ H _ K _ _ _ B _ f =>
    GroupScheme.conjClassesMap_injective_of_isAlgClosed k H K B f, ?_⟩
  intro L _ _ H _ e S hS d
  obtain ⟨v, hv⟩ := hS
  refine ⟨fun z₁ z₂ => Subtype.ext ?_⟩
  have h := congrFun (z₁.2.trans z₂.2.symm) ⟨v, hv⟩
  exact GroupScheme.conjClassesMap_injective_of_isAlgClosed L H (AlgebraicClosure L)
    (localClosure L v) (closureMap L e v) h

end Langlands.Stabilization.Geometric.Descent
