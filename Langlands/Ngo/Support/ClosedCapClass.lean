import Langlands.Ngo.Support.CapPullback
import Langlands.Ngo.Support.PointGrading

/-! # Restriction of cap classes to the closed geometric point -/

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

/-- On a strictly henselian local base the actual pullback with its unit and
shift constraints gives the bijection between classes and their closed fibres. -/
def ClosedCapClassStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (K : Type u) [Field K]
    [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ H : Db ℓ (Spec (.of R)), Function.Bijective (pullCapClass ℓ h (H := H))

end Langlands.Ngo.Support
