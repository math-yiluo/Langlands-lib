import Langlands.Ngo.Support.CoveredTraceCaps

/-! # The action trace over a field in the two product coordinates -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor
open Langlands.Geometry.Perverse Langlands.Ngo.Counting Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

set_option maxHeartbeats 900000

/-- Form the external product with the comparison preserving the smooth
trace in action coordinates. On a proper fibre this realizes the action
integral on ordinary classes. If this comparison also preserves the
projection trace, the map is the relative cap in projection coordinates. -/
def FieldTraceCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d G.X.hom]
    (M Z : Over (Spec (.of K))) [IsProper M.hom] [IsProper Z.hom]
    (a : SchemeAction G M) (p : Z ⟶ G.X) (q : Z ⟶ M)
    (sq : IsPullback p q (toPoint G.X) (toPoint M)),
    let m := a.act p q
    ∃ sa : IsPullback p m (toPoint G.X) (toPoint M),
      SmoothOfRelativeDimension d m.left ∧
      (∃! r, IsRelativeTraceComparison ℓ sa d r) ∧
      ∀ r, IsRelativeTraceComparison ℓ sa d r →
        let w := sq.w.symm.trans sa.w
        let c := relativeKunnethMap ℓ sq d r ≫ (relativeTransfer ℓ w d).hom ≫
          (boundedConstructibleLowerShriek ℓ (toPoint M)).map (smoothTrace ℓ m d)
        IsIso (relativeKunnethMap ℓ sq d r) ∧ RealizesActionTrace ℓ c d a ∧
          (IsRelativeTraceComparison ℓ sq d r → IsRelativeCap ℓ sq w d c)

end Langlands.Ngo.Support
