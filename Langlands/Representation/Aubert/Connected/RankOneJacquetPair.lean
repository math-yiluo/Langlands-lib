import Langlands.Representation.Aubert.Connected.LeviOpposition
import Langlands.Representation.Aubert.Connected.FamilyAdjunction

/-! # The two Jacquet layers in relative rank one -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Aubert.General.RationalPointFamily.Connected
open GroupScheme
attribute [local instance] leviFamilyPreadditive

/-- The map from the opposite layer is the unit of the second adjunction
transported through the square of opposition. Together with the first
counit it has both universal properties of a short exact sequence. -/
def HasTwoJacquetLayers {C B : Type*} [Category* C] [Preadditive C]
    [Category* B] [Preadditive B] {p : C ⥤ B} {i : B ⥤ C} {W : B ⥤ B}
    (a : p ⊣ i) (b : W ⋙ i ⊣ p) (s : W ⋙ W ≅ 𝟭 B) : Prop :=
  ∃ κ : W ⟶ i ⋙ p,
    (∀ Y, κ.app Y = b.unit.app (W.obj Y) ≫ p.map (i.map (s.hom.app Y))) ∧
    (∀ Y, κ.app Y ≫ a.counit.app Y = 0) ∧
    (∀ Y, Mono (κ.app Y)) ∧
    (∀ Y Z (f : Z ⟶ p.obj (i.obj Y)), f ≫ a.counit.app Y = 0 →
      ∃ g : Z ⟶ W.obj Y, g ≫ κ.app Y = f) ∧
    (∀ Y, Epi (a.counit.app Y)) ∧
    (∀ Y Z (f : p.obj (i.obj Y) ⟶ Z), κ.app Y ≫ f = 0 →
      ∃ g : Y ⟶ Z, a.counit.app Y ≫ g = f)

set_option maxHeartbeats 1200000 in
/-- For the actual family of maximal proper Levis, the first unit is
monic and the two adjunctions give the Jacquet layers for every choice
of second adjunction with the prescribed opposition. -/
def RankOneJacquetPairStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [Fintype (SimpleRoot i ν)] [LinearOrder (SimpleRoot i ν)] [Fintype (Weyl i)]
    (t : ℕ) (_ : t + 1 = Fintype.card (SimpleRoot i ν))
    (D : LeviOpposition.{u,v} hG i ν hi hν t),
    let p := jacquetFamily.{u,v} hG i ν hi hν t
    let j := inductionSum.{u,v} hG i ν hi hν t
    let a := frobeniusSum.{u,v} hG i ν hi hν t
    p.Additive ∧ j.Additive ∧ (∀ X, Mono (a.unit.app X)) ∧
      ∀ b : D.W ⋙ j ⊣ p, HasTwoJacquetLayers a b D.s

end Langlands.Aubert.General.RationalPointFamily.Connected
