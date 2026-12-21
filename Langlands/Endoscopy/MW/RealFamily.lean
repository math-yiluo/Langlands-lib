import Langlands.Endoscopy.MW.KSpaceRestriction
import Langlands.Endoscopy.MW.PureFrame

/-! # Real families and finiteness of the projected classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

/-- Finiteness of the image of simply connected real cohomology. -/
def RealImageFiniteStatement : Prop :=
  ∀ A : Component ℝ, Finite (FixedClasses A (Iso.refl _))

/-- The given component, including its derived inclusion and cover, occurs in the family. -/
def RealComponentExistenceStatement : Prop :=
  ∀ A : Component ℝ, ∃ (H : LocalKGroup ℝ) (i : H.Index), H.component i = A

/-- Criteria for existence and the passage to a twisted space with prescribed origin. -/
def RealFamilyStatement : Prop :=
  (RealPureChartStatement → (RealComponentExistenceStatement ↔ RealImageFiniteStatement)) ∧
  (RealComponentExistenceStatement → OrdinaryFamilyExistenceStatement ∧ KSpaceExistenceStatement)

end Langlands.Endoscopy.MW
