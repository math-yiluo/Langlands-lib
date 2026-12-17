import Langlands.Ngo.Hitchin.ParameterBaseChange
import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Langlands.Ngo.Hitchin.Picard

/-!
# Comparing centralizers on the pointed and regular families

In Ngô §6.1 the pointed charts may use marks defined over an extension
of the ground field. Restrict the comparison of families to the pointed
base on one side and the generically regular base on the other.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Hitchin

/-- A cartesian comparison of the original families induces one from
the pointed family to the original generically regular family. Under
this comparison, compatible coefficient groups give compatible
centralizers for the restricted parameters. -/
def PointedCentralizerComparisonStatement : Prop :=
  ∀ (B₀ B : Scheme.{u}) (X₀ : Over B₀) (X : Over B) [Smooth X₀.hom] [Smooth X.hom]
    (A₀ : Over B₀) (A : Over B) (C₀ : Over X₀.left) (T C : Over X.left)
    (a₀ : Parameter X₀ C₀ A₀) (a : Parameter X C A)
    (p : C.left ⟶ C₀.left) (s : A.left ⟶ A₀.left)
    (t : (family X A).left ⟶ (family X₀ A₀).left), ComparesParameters a₀ a p s t →
    ∀ (rs₀ : C₀.left.Opens) (rs : C.left.Opens)
      (r : (regularBase X rs a).left ⟶ (regularBase X₀ rs₀ a₀).left),
      r ≫ (regularInclusion X₀ rs₀ a₀).left = (regularInclusion X rs a).left ≫ s →
    ∀ (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X),
    let S := pointedSpace X rs a π x
    let D := regularBase X₀ rs₀ a₀
    let c := pointedParameter X rs a π x
    let c₀ := regularParameter X₀ rs₀ a₀
    let g := forgetToRegular X rs a π (fixedMark X x A) ≫ r
    let j : S ⟶ A := Over.homMk (forgetLift X rs a π (fixedMark X x A)) (by rfl)
    ∃! u : (family X S).left ⟶ (family X₀ D).left,
      u ≫ ((Over.pullback X₀.hom).map (regularInclusion X₀ rs₀ a₀)).left =
        ((Over.pullback X.hom).map j).left ≫ t ∧
      ComparesParameters c₀ c p g u ∧
      ∀ (J₀ : CommGroupScheme C₀.left) (J : CommGroupScheme C.left),
        (J ≅ (CommGroupScheme.baseChange p).obj J₀) →
          Nonempty (centralizer X J c ≅ (CommGroupScheme.baseChange u).obj (centralizer X₀ J₀ c₀))

end Langlands.Ngo.Hitchin
