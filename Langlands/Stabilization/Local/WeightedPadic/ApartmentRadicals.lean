import Langlands.Stabilization.Local.WeightedPadic.SemistandardChambers
import Langlands.Stabilization.Local.WeightedPadic.ChamberSeparation
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Root groups on a fixed apartment and in cocharacter centralizers -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace GMFamily

universe u v

/-- Group together the rational root groups whose roots give the same
vector on the chosen apartment. -/
def apartmentRootGroups {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    (f : B →ₗ[ℝ] V T) (r : B) : Subgroup (rationalPoints G) :=
  ⨆ α ∈ relativeRoots i, ⨆ (_ : apartmentRoot f α = r), (RelativeRoot.subgroup i α).rationalPoints

/-- The same root groups generate dynamic radicals in the ambient group
and, after restricting the positive set, in each represented Levi. -/
def ApartmentRadicalsStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G},
    IsConnectedReductive G → IsMaximalSplitTorus i →
    ∀ {B : Type v} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
      {f : B →ₗ[ℝ] V T} {R : Finset B}, ApartmentRootImage i f R →
    ∀ {P : Finset B} {ξ : cocharacterLattice T}, RealizesRootSet i f P ξ →
      (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).rationalPoints =
        rootRadical (apartmentRootGroups i f) P ∧
      ∀ {S : Finset B} {ζ : cocharacterLattice T}, RealizesRootSet i f S ζ →
      ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
        [LocallyOfFiniteType H.X.hom] {s : T.toGrp ⟶ H} {j : H ⟶ G},
        IsConnectedReductive H → IsMaximalSplitTorus s → s ≫ j = i →
        (Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ i)).IsRepresentedBy j →
        (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ s)).rationalPoints.map
          (rationalPoints.map j) = rootRadical (apartmentRootGroups i f) (P ∩ leviRoots R S) ∧
        (Dynamic.unipotent (CommGroupScheme.groupHom ξ ≫ i)).rationalPoints ⊓
          (rationalPoints.map j).range = rootRadical (apartmentRootGroups i f) (P ∩ leviRoots R S)

#check ApartmentRadicalsStatement

end Langlands.Stabilization.Local.WeightedPadic
