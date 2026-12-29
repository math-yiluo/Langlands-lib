import Langlands.Endoscopy.Weighted.FacetRechart

/-! # Paired transporters through a restriction of charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Paired transporters of a subsystem chart stay paired in the ambient
charts it restricts from, under the prime and rank bound. -/
def PairedTransportersRestrictStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} {M : Chart S P} {M' : Chart S Q}
    {h : S ⊆ R} {j : M.G ⟶ C.G} {j' : M'.G ⟶ E.G} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.Restricts M h j → E.Restricts M' h j' →
  ∀ (g : GeometricLie.Points (SeparableClosure F) M.G)
    (g' : GeometricLie.Points (SeparableClosure L) M'.G),
    M.PairedTransporters M' g g' → C.PairedTransporters E (g ≫ j.hom.hom) (g' ≫ j'.hom.hom)

end Langlands.Endoscopy.Weighted.Facet
