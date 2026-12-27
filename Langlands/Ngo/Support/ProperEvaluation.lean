import Langlands.Ngo.Support.ActionCube
import Langlands.Ngo.Support.ActionIntegral

/-! # Coefficient maps for the action on a proper family -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 600000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Proper evaluation specifies a unique coefficient map. It gives an
isomorphism on a pullback square. Along identity maps it yields the
standard identification, including on changing the parameters. -/
def ProperEvaluationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S X : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (f : X ⟶ S) [IsProper f.left],
    let u : (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (𝟙 S)).obj
        (relativeCompact ℓ f) ⟶ relativeCompact ℓ f :=
      (boundedConstructibleUpperStarId (Profinite.padicAlgClRingObj ℓ) ℓ S).hom.app
        (relativeCompact ℓ f)
    (∀ (S' X' : Over (Spec (.of k)))
      [LocallyOfFiniteType S'.hom] [QuasiCompact S'.hom] [IsSeparated S'.hom]
      [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
      (f' : X' ⟶ S') [IsProper f'.left] (t : X' ⟶ X) (r : S' ⟶ S) (sf : CommSq t f' f r),
      (∃! b, IsEvaluationMap ℓ sf b) ∧
      (IsPullback t f' f r → ∀ b, IsEvaluationMap ℓ sf b → IsIso b)) ∧
    (∀ sf : CommSq (𝟙 X) f f (𝟙 S), IsEvaluationMap ℓ sf u) ∧
    ∀ (G G' : Over (Spec (.of k)))
      [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
      [LocallyOfFiniteType G'.hom] [QuasiCompact G'.hom] [IsSeparated G'.hom]
      (g : G ⟶ S) (g' : G' ⟶ S) (h : G' ⟶ G) (w : h ≫ g = g')
      (sg : CommSq h g' g (𝟙 S)),
      actionComparison ℓ (f := f) (f' := f) sg u = (actionTriangle ℓ w (relativeCompact ℓ f)).inv

end Langlands.Ngo.Support
