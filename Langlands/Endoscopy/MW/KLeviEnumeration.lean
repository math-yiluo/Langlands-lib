import Langlands.Endoscopy.MW.KLeviLift

/-! # Classifying the components of a real K-Levi space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW
namespace KLeviSpace
variable {K : KSpace} {L : KLeviSpace K} {i : L.support} {B : L.Cover i}

/-- Assign the projected class of a lifted comparison to each supported index. -/
def componentClass (C : ∀ j, L.LiftedComparison i j B) (j : L.support) :
    FixedClasses B.component (L.part i).origin.actM :=
  Quotient.mk (projectedSetoid _ _) (C j).v

end KLeviSpace

/-- The indexing assertion of MW I.3.5 (1) for every base component and every
choice of simply connected lifts of the comparisons. -/
def KLeviEnumerationStatement : Prop :=
  ∀ (K : KSpace) (L : KLeviSpace K) (i : L.support) (B : L.Cover i),
    Nonempty (∀ j, L.LiftedComparison i j B) ∧
    ∀ C : ∀ j, L.LiftedComparison i j B,
      Function.Bijective (KLeviSpace.componentClass C) ∧
      (∀ D : ∀ j, L.LiftedComparison i j B,
        KLeviSpace.componentClass D = KLeviSpace.componentClass C) ∧
      ∀ c : Cochain B.component, Frame.IsCocycle B.component c →
        FixedImage B.component (L.part i).origin.actM c →
        ∃! j, Frame.SameImage B.component c (C j).v.val

end Langlands.Endoscopy.MW
