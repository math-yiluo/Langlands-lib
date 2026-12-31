import Langlands.GroupScheme.Rational.RationalCocharacterParabolicModels
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup

/-! # Intermediate Levis in a common split apartment -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme

universe u

/-- The centralizer of a direction central in the smaller group, with the
inclusions and restrictions of automorphisms used at a face. -/
structure IntermediateApartmentLevi {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (t : T.toGrp ⟶ M) (m : M ⟶ G) (ζ : cocharacterLattice T) where
  H : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive H
  j : H ⟶ G
  l : M ⟶ H
  s : T.toGrp ⟶ H
  closed : IsClosedSubgroup j
  maximal : IsMaximalSplitTorus s
  comp : l ≫ j = m
  torus : t ≫ l = s
  ambient : s ≫ j = i
  represents : (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j
  inner : ∀ ξ : cocharacterLattice T,
    (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i)).IsRepresentedBy m →
    (Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ s)).IsRepresentedBy l
  action : ∀ δ : G ≅ G, (CommGroupScheme.groupHom ζ ≫ i) ≫ δ.hom = CommGroupScheme.groupHom ζ ≫ i →
    ∃ e : H ≅ H, e.hom ≫ j = j ≫ δ.hom

/-- A central cocharacter in the smaller group gives a compatible intermediate
Levi whenever the given torus is maximal split in the ambient group. -/
def IntermediateApartmentLeviStatement : Prop :=
  ∀ {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    (t : T.toGrp ⟶ M) (m : M ⟶ G), IsConnectedReductive G → IsMaximalSplitTorus i →
    t ≫ m = i → ∀ ζ : cocharacterLattice T, IsCentral (CommGroupScheme.groupHom ζ ≫ t) →
    Nonempty (IntermediateApartmentLevi i t m ζ)

#check IntermediateApartmentLeviStatement

end Langlands.Stabilization.Local.WeightedPadic
