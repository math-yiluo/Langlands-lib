import Langlands.Endoscopy.MW.Parabolic
import Langlands.Stabilization.Geometric.Frame
import Langlands.GroupScheme.Torus.Induced
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement

/-! # A Levi and its inverse image in the simply connected cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

/-- `pre` is the inverse image of the Levi in the ambient simply connected
cover. Its derived subgroup `sc` covers the derived subgroup of the Levi. -/
structure LeviCover (A : Component ℝ) (P : ParabolicPair A.G) where
  pre : GroupScheme (Spec (CommRingCat.of ℝ))
  j : pre ⟶ A.sc
  p : pre ⟶ P.M
  rep : ((SubgroupFunctor.range P.m).comap (A.π ≫ A.d)).IsRepresentedBy j
  comm : j ≫ A.π ≫ A.d = p ≫ P.m
  reductive : IsConnectedReductive pre
  sc : GroupScheme (Spec (CommRingCat.of ℝ))
  δ : sc ⟶ pre
  derivedPre : IsDerivedSubgroup δ
  der : GroupScheme (Spec (CommRingCat.of ℝ))
  d : der ⟶ P.M
  derived : IsDerivedSubgroup d
  π : sc ⟶ der
  cover : IsSimplyConnectedCover π
  cover_comp : π ≫ d = δ ≫ p
  torus : CommGroupScheme (Spec (CommRingCat.of ℝ))
  q : pre ⟶ torus.toGrp
  quotient : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range δ) q
  induced : IsInducedTorus torus

namespace LeviCover
variable {A : Component ℝ} {P : ParabolicPair A.G} (B : LeviCover A P)

/-- The component equipped with this choice of simply connected cover. -/
def component : Component ℝ :=
  ⟨P.M, P.levi.isConnectedReductive, B.der, B.d, B.derived, B.sc, B.π, B.cover⟩

/-- Inclusion of the Levi simply connected cover into the ambient one. -/
abbrev inclusion : B.sc ⟶ A.sc := B.δ ≫ B.j

end LeviCover

/-- The inverse image has induced cocenter, and every geometric correction
can be made in the simply connected cover up to left multiplication by the Levi. -/
def LeviCoverStatement : Prop :=
  ∀ (A : Component ℝ) (P : ParabolicPair A.G), Nonempty (LeviCover A P) ∧
    ∀ g : barSpec ℝ ⟶ A.G.X, ∃ (m : barSpec ℝ ⟶ P.M.X) (x : barSpec ℝ ⟶ A.sc.X),
      A.project x = (m ≫ P.m.hom.hom) * g

end Langlands.Endoscopy.MW
