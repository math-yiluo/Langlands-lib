import Langlands.GroupScheme.SectionOrbitStabilizer
import Langlands.GroupScheme.Reductive.Basic

/-! # Specialization of stabilizer containment along a smooth parameter space -/

universe u

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.ActionStabilizer

/-- Containment on a dense family of rational fibres propagates on every
test where a transporter from the section is given. -/
def SectionOrbitSpecializationStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G B : GroupScheme (Spec (CommRingCat.of k))} (i : B ⟶ G), IsClosedSubgroup i →
    ∀ {C Z T : Over (Spec (CommRingCat.of k))} [Smooth T.hom]
      (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z) (x : T ⟶ Z),
      b.hom ≫ χ = snd G.X Z ≫ χ → ε ≫ χ = 𝟙 C → Smooth (sectionOrbit b ε).left →
      (∀ U : T.left.Opens, (U : Set T.left).Nonempty →
        ∃ a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ T,
          a.left (IsLocalRing.closedPoint k) ∈ U ∧
          ∀ g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k)) ⟶ G.X,
            b.act g (a ≫ x) = a ≫ x → g ∈ (SubgroupFunctor.range i).carrier _) →
      ∀ {W : Over (Spec (CommRingCat.of k))} (t : W ⟶ T) (q : W ⟶ G.X),
        b.act q (((t ≫ x) ≫ χ) ≫ ε) = t ≫ x →
        ∀ g : W ⟶ G.X, b.act g (t ≫ x) = t ≫ x → g ∈ (SubgroupFunctor.range i).carrier W

end Langlands.GroupScheme.ActionStabilizer

#check Langlands.GroupScheme.ActionStabilizer.SectionOrbitSpecializationStatement
#print Langlands.GroupScheme.ActionStabilizer.SectionOrbitSpecializationStatement
#print axioms Langlands.GroupScheme.ActionStabilizer.SectionOrbitSpecializationStatement
