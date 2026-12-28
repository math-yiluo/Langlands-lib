import Langlands.Ngo.Support.ProperEvaluation
import Langlands.Ngo.Support.IntegralBaseChange

/-! # Base change for the cap action on a proper family -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 900000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- The evaluation and trace comparisons identify the pulled-back cap
with the cap attached to the base-changed action. -/
def ActionBaseChangeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S S' G G' X X' Z Z' : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType S'.hom] [QuasiCompact S'.hom] [IsSeparated S'.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType G'.hom] [QuasiCompact G'.hom] [IsSeparated G'.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
    (p : Z ⟶ G) (q m : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S) [IsProper f.left]
    (p' : Z' ⟶ G') (q' m' : Z' ⟶ X') (g' : G' ⟶ S') (f' : X' ⟶ S') [IsProper f'.left]
    (sq : IsPullback p q g f) (sa : IsPullback p m g f)
    (sq' : IsPullback p' q' g' f') (sa' : IsPullback p' m' g' f')
    (r : S' ⟶ S) (h : G' ⟶ G) (t : X' ⟶ X) (v : Z' ⟶ Z)
    (sg : IsPullback h g' g r) (sf : IsPullback t f' f r),
    CommSq v p' p h → CommSq v q' q t → CommSq v m' m t →
    let R := Profinite.padicAlgClRingObj ℓ
    ∀ (d : ℕ) [SmoothOfRelativeDimension d g.left],
    let F := boundedConstructibleUpperStar R ℓ r
    let A := relativeCompact ℓ f
    let W := (boundedConstructibleUpperStar R ℓ g).obj (relativeCompact ℓ f)
    let W' := (boundedConstructibleUpperStar R ℓ g').obj (relativeCompact ℓ f')
    ∀ (a : W ⟶ W) (a' : W' ⟶ W'),
      IsGeometricAction ℓ sq sa a → IsGeometricAction ℓ sq' sa' a' →
      ∃ i : F.obj A ≅ relativeCompact ℓ f', IsEvaluationMap ℓ sf.toCommSq i.hom ∧
        ∃ z, IsRelativeTraceComparison ℓ sg d z ∧ IsIso (relativeHomologyMap ℓ sg d z) ∧
          Functor.LaxMonoidal.μ F (relativeHomology ℓ g d) A ≫
              F.map (actionIntegral ℓ g d a) ≫ i.hom =
            relativeHomologyMap ℓ sg d z ▷ F.obj A ≫
              relativeHomology ℓ g' d ◁ i.hom ≫ actionIntegral ℓ g' d a'

end Langlands.Ngo.Support
