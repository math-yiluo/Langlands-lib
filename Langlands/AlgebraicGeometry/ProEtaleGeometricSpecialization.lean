import Langlands.AlgebraicGeometry.ProEtaleGeometricGermComparison
import WeilConjectures.AlgebraicGeometry.CondensedQbarCoefficientConstruction
import Mathlib.CategoryTheory.Sites.Point.Category

/-! # Specialization between geometric points of the small pro-étale site -/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.AlgebraicGeometry

/-- If `s` specializes to `t`, there exists a morphism of the chosen site points
whose natural transformation sends lifts of the special point to lifts of the
general point. Their images specialize on every weakly étale neighbourhood. -/
def ProEtaleGeometricSpecializationStatement : Prop :=
  ∀ (X : Scheme.{u}) (s t : X), s ⤳ t →
    ∃ f : geometricProEtalePoint (geometricPoint X s) ⟶
        geometricProEtalePoint (geometricPoint X t),
      ∀ (U : X.ProEt) (x : Over.mk (geometricPoint X t) ⟶ (Scheme.ProEt.forget X).obj U),
        let y := (f.hom.app U ⟨x⟩).down
        y.left (closedPoint (AlgebraicClosure (X.residueField s))) ⤳
          x.left (closedPoint (AlgebraicClosure (X.residueField t)))

end Langlands.AlgebraicGeometry
