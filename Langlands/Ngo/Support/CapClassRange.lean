import Langlands.Ngo.Support.ClosedCapClass
import Langlands.Ngo.Support.CapStalkComparison

/-! # Lifting classes through a geometric homology map -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal capPullMonoidal

/-- If the class on the geometric point factors through `l`, it lifts to a
local class whose value on the closed stalk lies in the image of `l` in
ordinary degree minus one. The comparison can be any natural isomorphism. -/
def CapClassRangeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (K : Type u) [Field K]
    [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (e : stalk ℓ (Spec (.of R)) (closedPoint R) (-1) ≅ pull ℓ h ⋙ pointDbGrade ℓ K (-1))
      (H : Db ℓ (Spec (.of R))) (P : Db ℓ (point K).left) (l : P ⟶ (pull ℓ h).obj H)
      (b : (𝟙_ (Db ℓ (point K).left)) ⟦(1 : ℤ)⟧ ⟶ P),
      ∃ (a : (𝟙_ (Db ℓ (Spec (.of R)))) ⟦(1 : ℤ)⟧ ⟶ H)
        (w : (pointDbGrade ℓ K (-1)).obj P),
        pullCapClass ℓ h a = b ≫ l ∧
        (pointDbGrade ℓ K (-1)).map l w = e.hom.app H (capClassValue ℓ (Spec (.of R)) (closedPoint R) H a)

end Langlands.Ngo.Support
