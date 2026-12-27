import Langlands.Ngo.Support.ActionIntegral

/-! # Base change for integration over smooth parameter spaces -/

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

/-- For a change of base, the integral of the pulled-back endomorphism
intertwines with the original integral via trace-normalized homology. -/
def IntegralBaseChangeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S)
    (sq : IsPullback p q g f) (d : ℕ) [SmoothOfRelativeDimension d g.left],
    let R := Profinite.padicAlgClRingObj ℓ
    let U := boundedConstructibleUpperStar R ℓ g
    let F := boundedConstructibleUpperStar R ℓ f
    let V := boundedConstructibleUpperStar R ℓ q
    let W := boundedConstructibleUpperStar R ℓ p
    let θ := boundedConstructiblePullbackSquareComparison R ℓ sq.toCommSq
    ∀ (A : Db ℓ S.left) (a : U.obj A ⟶ U.obj A)
      (b : V.obj (F.obj A) ⟶ V.obj (F.obj A)),
      W.map a ≫ θ.inv.app A = θ.inv.app A ≫ b →
      ∀ r, IsRelativeTraceComparison ℓ sq d r →
        Functor.LaxMonoidal.μ F (relativeHomology ℓ g d) A ≫ F.map (actionIntegral ℓ g d a) =
          relativeHomologyMap ℓ sq d r ▷ F.obj A ≫ actionIntegral ℓ q d b
