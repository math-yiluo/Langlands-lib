import Langlands.GroupScheme.Rational.FixedGenericCocharacter

/-! # Aligning torus actions arising from the same outer automorphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme

universe u

/-- An action induced by a rational inner correction of the twist and
fixing a regular cocharacter on the specified torus. -/
structure BasedApartmentAction {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (θ : G ≅ G) {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) where
  g : Over.mk (𝟙 _) ⟶ G.X
  σ : T ≅ T
  compat : i ≫ θ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ i
  ν : cocharacterLattice T
  fixed : ν ≫ σ.hom = ν
  generic : IsGenericCocharacter i ν

/-- The rational normalizer can carry one based action to any other,
identifying the two fixed apartments by a change of parametrization. -/
def ApartmentAlignmentStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (θ : G ≅ G), IsConnectedReductive G → ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G), IsMaximalSplitTorus i → Nonempty (BasedApartmentAction θ i) ∧
      ∀ A B : BasedApartmentAction θ i, ∃ (n : Over.mk (𝟙 _) ⟶ G.X) (τ : T ≅ T),
        IsNormalizingPoint i n τ ∧ A.σ ≪≫ τ = τ ≪≫ B.σ

#check ApartmentAlignmentStatement

end Langlands.Stabilization.Local.WeightedPadic
