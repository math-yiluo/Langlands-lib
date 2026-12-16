import Langlands.Ngo.Hitchin.PointedTorsor
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Evaluation and the geometry of the pointed parameter space

The pullback argument in Ngô §5.3.1 and Lemma 5.3.2, for a fixed mark.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {T C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C) (x : Over.mk (𝟙 B) ⟶ X)

/-- A fixed mark viewed as a family of marks indexed by `A`. -/
def fixedMark (A : Over B) : A ⟶ X :=
  Over.homMk (A.hom ≫ x.left) (by rw [Category.assoc, Over.w]; exact Category.comp_id _)

/-- Evaluation of the characteristic on the entire parameter scheme at a fixed mark. -/
def evaluateAtMark : A ⟶ (Over.pullback x.left).obj C :=
  Over.homMk (pullback.lift (mark X (fixedMark X x A) ≫ a.left) A.hom (by
    rw [Category.assoc, Over.w]
    exact pullback.lift_snd _ _ _)) (pullback.lift_snd _ _ _)

/-- The regular semisimple open in the toral fibre at the mark. -/
def regularToralFibre : ((Over.pullback x.left).obj T).left.Opens :=
  (pullback.fst T.hom x.left ≫ π.left) ⁻¹ᵁ rs

/-- Map from the regular semisimple toral fibre to the characteristic fibre. -/
def regularToralMap : (regularToralFibre X rs π x).toScheme ⟶
    ((Over.pullback x.left).obj C).left :=
  (regularToralFibre X rs π x).ι ≫ ((Over.pullback x.left).map π).left

/-- Geometric part of Lemma 5.3.2. The square with the entire parameter
scheme uses the regular open of the toral fibre. Smoothness and geometric
irreducibility of evaluation and of the toral fibre pass to the pointed base. -/
def PointedEvaluationStatement : Prop :=
  ∀ {B : Scheme.{u}} (X : Over B) (A : Over B) (T C : Over X.left)
    (π : T ⟶ C) (rs : C.left.Opens) (a : Parameter X C A) (x : Over.mk (𝟙 B) ⟶ X),
    let P := pointedBase X rs a π (fixedMark X x A)
    let u := forgetLift X rs a π (fixedMark X x A)
    let V := regularToralFibre X rs π x
    let e := (evaluateAtMark X a x).left
    let t := ((Over.pullback x.left).obj T).hom
    ∃ g : P.left ⟶ V.toScheme,
      g ≫ V.ι ≫ pullback.fst T.hom x.left =
        pointedLift X rs a π (fixedMark X x A) ≫ cameralLift X π a ∧
      IsPullback g u (regularToralMap X rs π x) e ∧
      (Smooth e → GeometricallyIrreducible e →
        Smooth g ∧ GeometricallyIrreducible g ∧
        (Smooth t → GeometricallyIrreducible t → Surjective (V.ι ≫ t) →
          Smooth (u ≫ A.hom) ∧ GeometricallyIrreducible (u ≫ A.hom)))

end Langlands.Ngo.Hitchin
