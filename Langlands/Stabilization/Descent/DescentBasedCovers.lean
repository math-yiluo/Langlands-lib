import Langlands.Stabilization.Descent.NonstandardCoverIsogeny

/-! # Simply connected derived covers of the chosen pinned group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy.Weighted Endoscopy.Nonstandard Nonstandard

/-- Existence in algebraic closure coordinates, and comparison over the
same group both on the groups and on integral cocharacters. -/
def DescentBasedCoversStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] (H : Pinned F), IsConnectedReductive H.group →
    (∃ (G : Pinned F) (X : DiagramDerivedCover G H), CoverIsogeny.Based X) ∧
    ∀ (G G' : Pinned F) (X : DiagramDerivedCover G H) (X' : DiagramDerivedCover G' H),
      CoverIsogeny.Based X → CoverIsogeny.Based X' →
      ∃ a : TorusPairIso G G', a.groupIso.hom ≫ X'.π = X.π ∧ ∀ y, X'.e (a.push y) = X.e y

end Langlands.Stabilization.Descent
