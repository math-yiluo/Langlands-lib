import Langlands.Ngo.Hitchin.AnisotropicOpen
import Langlands.Ngo.Hitchin.PicardModification

/-!
# Transport of the neutral component comparison to the original family

At a geometric point, a cartesian comparison of the two families of
curves identifies curves over the very same field. This permits the
stalk comparison of Ngô §5.5 to be used on the original base in §6.1.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u v

namespace Langlands.Ngo.Hitchin

/-- Transport components through a cartesian comparison of parameterized
curves and an isomorphism of the centralizer with the pullback. For the
neutral model, the relative description on the new base then gives the
comparison with geometric components on the original base. -/
def NeutralStalkTransportStatement : Prop :=
  ∀ (B₀ B : Scheme.{u}) (X₀ : Over B₀) (D : Over B₀) (C₀ : Over X₀.left)
    (J₀ : CommGroupScheme C₀.left) (c : Parameter X₀ C₀ D)
    (X : Over B) (Y : Over B) (C : Over X.left) (J : CommGroupScheme C.left)
    (a : Parameter X C Y) (f : Y.left ⟶ D.left) (b : (family X Y).left ⟶ (family X₀ D).left),
    IsPullback b (projection X Y) (projection X₀ D) f →
    (centralizer X J a ≅ (CommGroupScheme.baseChange b).obj (centralizer X₀ J₀ c)) →
    (∀ (K : Type u) [Field K] (z : Spec (CommRingCat.of K) ⟶ Y.left),
      Nonempty (componentsAt X J a z ≃ componentsAt X₀ J₀ c (z ≫ f))) ∧
    ∀ [Smooth J.X.hom] (h : GeometricCentralizersAffine X J a)
      (G : Type v) [Group G] (M : Type u) [AddCommGroup M] (ρ : Representation ℤ G M)
      (p : Y.left → Subgroup G × Subgroup G)
      (q : GeometricComponentMaps (geometricPicardGroup X J a h) M),
      Realizes (picardFamilies X J a h) q (neutralRelations ρ ∘ p) →
        NeutralStalkComparison X₀ J₀ c f ρ p

end Langlands.Ngo.Hitchin
