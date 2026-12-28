import Langlands.Ngo.Support.FiberCapFreeness
import Langlands.Ngo.Support.CoveredTraceCaps
import Langlands.Ngo.Support.GeometricCaps
import Langlands.Ngo.Support.ClosedCapClass

/-! # Local generators from a proper action on the whole fibre -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse
open Langlands.Ngo.Counting Langlands.CategoryTheory
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal
attribute [local instance] cupAdditive

/-- The normalized trace for the action on a proper fibre realizes the
local cap generators on a free module, assuming ample nonvanishing. -/
def ProperTraceCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
    [GeometricallyConnected G.X.hom] (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (X : Over (Spec (.of K))) [IsProper X.hom] (a : SchemeAction G X),
      (∀ x : point K ⟶ X, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ L : LineBundle X.left, L.IsAmple →
    ∀ (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
      [TopologicalSpace.NoetherianSpace (Spec (.of R))] (h : (point K).left ⟶ Spec (.of R)),
      (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
        upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (H A : Db ℓ (Spec (.of R))) (c : H ⊗ A ⟶ A),
      RealizesActionTrace ℓ (pullCapAction ℓ h c) d a →
      GeometricCapProduct ℓ h c (fiberHomology ℓ G.X d 1 : Type _)

end Langlands.Ngo.Support
