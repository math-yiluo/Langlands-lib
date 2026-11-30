import Langlands.AbelianScheme.CurveAlbanese

/-! # The difference map of a curve mapping to an abelian scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {S C : Scheme.{u}}

/-- The first point `(P₁, P₂) ↦ i(P₁)` of `C ×_S C` in `A`, as a morphism over `S` from
`C ×_S C` (with structure morphism through the first projection) to `A`. -/
def curveFirstPoint (A : AbelianScheme S) (c : C ⟶ S) (i : C ⟶ A.X.left)
    (hi : i ≫ A.X.hom = c) : Over.mk (pullback.fst c c ≫ c) ⟶ A.X :=
  Over.homMk (pullback.fst c c ≫ i) (by simp [hi])

/-- The second point `(P₁, P₂) ↦ i(P₂)` of `C ×_S C` in `A`, as a morphism over `S` from
`C ×_S C` (with structure morphism through the first projection) to `A`. -/
def curveSecondPoint (A : AbelianScheme S) (c : C ⟶ S) (i : C ⟶ A.X.left)
    (hi : i ≫ A.X.hom = c) : Over.mk (pullback.fst c c ≫ c) ⟶ A.X :=
  Over.homMk (pullback.snd c c ≫ i) (by simp [hi, pullback.condition])

/-- The difference map `C ×_S C ⟶ A`, `(P₁, P₂) ↦ i(P₁) - i(P₂)`, of an `S`-morphism
`i : C ⟶ A` from a scheme `c : C ⟶ S` to an abelian scheme `A` over `S`. The group law of
`A` is written multiplicatively, so the difference is the quotient of the first point by the
second in the group of `S`-morphisms from `C ×_S C` to `A`. -/
def curveDifference (A : AbelianScheme S) (c : C ⟶ S) (i : C ⟶ A.X.left)
    (hi : i ≫ A.X.hom = c) : pullback c c ⟶ A.X.left :=
  (curveFirstPoint A c i hi / curveSecondPoint A c i hi).left

/-- The difference map is a morphism over `S`, where `C ×_S C` lies over `S` through the
first projection. -/
@[reassoc (attr := simp)]
theorem curveDifference_comp_hom (A : AbelianScheme S) (c : C ⟶ S) (i : C ⟶ A.X.left)
    (hi : i ≫ A.X.hom = c) :
    curveDifference A c i hi ≫ A.X.hom = pullback.fst c c ≫ c :=
  Over.w (curveFirstPoint A c i hi / curveSecondPoint A c i hi)

/-- The difference map vanishes on the diagonal: the diagonal `C ⟶ C ×_S C` followed by the
difference map is the structure morphism of `C` followed by the unit section of `A`. -/
theorem diagonal_comp_curveDifference (A : AbelianScheme S) (c : C ⟶ S) (i : C ⟶ A.X.left)
    (hi : i ≫ A.X.hom = c) :
    pullback.diagonal c ≫ curveDifference A c i hi = c ≫ η[A.X].left := by
  let d : Over.mk c ⟶ Over.mk (pullback.fst c c ≫ c) :=
    Over.homMk (pullback.diagonal c) (by simp)
  have h₁ : d ≫ curveFirstPoint A c i hi = d ≫ curveSecondPoint A c i hi := by
    ext
    simp [d, curveFirstPoint, curveSecondPoint]
  have h₂ : d ≫ (curveFirstPoint A c i hi / curveSecondPoint A c i hi) =
      SemiCartesianMonoidalCategory.toUnit (Over.mk c) ≫ η[A.X] := by
    rw [GrpObj.comp_div, h₁, div_self', Hom.one_def]
  have h₃ := congrArg CommaMorphism.left h₂
  simpa [d, curveDifference] using h₃

end Langlands.AbelianScheme
