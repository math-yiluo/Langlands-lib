import Langlands.Cohomology.ArtinComparison.ComplexAnalyticClosedPushforward
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticTwist
import StacksFrontier.AlgebraicGeometry.ProjectionFormula.Basic

/-! # Cohomology of twisted analytic direct images from a projective hyperplane -/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint

set_option backward.isDefEq.respectTransparency false in
/-- The projective analytic twist of a hyperplane direct image is the direct image
of the twist on the source. -/
def complexProjectiveHyperplanePushforwardTwistIso {n : ℕ}
    (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ)
    (G : SheafOfModules (complexHolomorphicRings (P n))) :
    let i := complexProjectiveHyperplane c k
    (complexProjectiveAnalyticTwist (n + 1) d).obj ((complexModulePushforward i).obj G) ≅
      (complexModulePushforward i).obj ((complexProjectiveAnalyticTwist n d).obj G) := by
  dsimp only
  let i := complexProjectiveHyperplane c k
  let L := complexProjectiveAnalyticTwistLine (n + 1) d
  let e := Stacks.AffineProjectionFormula.projectionFormulaIso (complexClosedQuotient i) G L
  exact e ≪≫ (complexModulePushforward i).mapIso (((complexAnalyticTensor (P n)).obj G).mapIso
    (complexProjectiveHyperplaneAnalyticTwistIso c k d))

/-- A twisted analytic direct image has the cohomology of the twist on the source. -/
def complexProjectiveHyperplaneTwistedCohomologyIso {n : ℕ}
    (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ) (q : ℕ)
    (G : SheafOfModules (complexHolomorphicRings (P n))) :
    let i := complexProjectiveHyperplane c k
    (complexAnalyticModuleCohomology (P (n + 1)) q).obj
        ((complexProjectiveAnalyticTwist (n + 1) d).obj ((complexModulePushforward i).obj G)) ≅
      (complexAnalyticModuleCohomology (P n) q).obj ((complexProjectiveAnalyticTwist n d).obj G) :=
  (complexAnalyticModuleCohomology (P (n + 1)) q).mapIso
      (complexProjectiveHyperplanePushforwardTwistIso c k d G) ≪≫
    complexAnalyticCohomologyClosedPushforwardIso (complexProjectiveHyperplane c k) q
      ((complexProjectiveAnalyticTwist n d).obj G)

/-- In every degree, the cohomology of the ambient twist of an analytic hyperplane
direct image agrees with the cohomology of the same twist on the hyperplane. -/
def ProjectiveHyperplaneTwistedCohomologyStatement : Prop :=
  ∀ (n : ℕ) (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)) (d : ℤ) (q : ℕ)
    (G : SheafOfModules (complexHolomorphicRings (P n))),
    let i := complexProjectiveHyperplane c k
    Nonempty ((complexAnalyticModuleCohomology (P (n + 1)) q).obj
        ((complexProjectiveAnalyticTwist (n + 1) d).obj ((complexModulePushforward i).obj G)) ≅
      (complexAnalyticModuleCohomology (P n) q).obj ((complexProjectiveAnalyticTwist n d).obj G))

theorem projectiveHyperplaneTwistedCohomology : ProjectiveHyperplaneTwistedCohomologyStatement :=
  fun _ c k d q G => ⟨complexProjectiveHyperplaneTwistedCohomologyIso c k d q G⟩

end Langlands.Cohomology.ArtinComparison
