import Langlands.Endoscopy.Weighted.FacetRechart
import Langlands.GroupScheme.Rational.LeviSubgroup

/-! # Maximal split tori of rational Levi factors in chart tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- A maximal split torus in the apartment of a rational Levi factor is a
maximal split torus in the apartment of the ambient chart. -/
def MaxApartmentLeviStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {M : Chart S P} {h : S ⊆ R} {j : M.G ⟶ C.G},
    C.Restricts M h j →
    (∃ (Q : GroupScheme (Spec (CommRingCat.of F))) (p : Q ⟶ C.G) (l : M.G ⟶ Q),
      IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = j) →
    M.MaxApartment → C.MaxApartment

end Langlands.Endoscopy.Weighted.Facet
