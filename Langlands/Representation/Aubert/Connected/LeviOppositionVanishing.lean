import Langlands.Representation.Aubert.Connected.LeviOpposition
import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-! # No natural opposition arrows at proper rank -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme
attribute [local instance] leviFamilyPreadditive

/-- Every natural transformation from the identity to the chosen opposition
on the whole Levi family vanishes at proper rank. -/
def LeviOppositionVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    (t : ℕ) (_ : t < Fintype.card (SimpleRoot i ν))
    (D : LeviOpposition.{u,v} hG i ν hi hν t)
    (δ : 𝟭 (LeviFamily.{u,v} hG i ν hi hν t) ⟶ D.W), δ = 0

end Langlands.Aubert.General.RationalPointFamily.Connected
