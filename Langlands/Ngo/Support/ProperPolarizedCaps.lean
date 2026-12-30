import Langlands.Ngo.Support.PolarizedCapModel
import Langlands.Ngo.Support.ProperTraceCaps

/-! # The radical quotient for a proper group acting on a projective fibre -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard Langlands.AlgebraicGeometry
open Langlands.Ngo.Counting Langlands.CategoryTheory
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal
attribute [local instance] cupAdditive

/-- Use a proper group acting with finite stabilizers and the trace
comparison on the whole geometric fibre to realize the cap product
model for a projection with radical kernel. -/
def ProperPolarizedCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
    [GeometricallyConnected G.X.hom] (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (M : Over (Spec (.of K))) [IsProper M.hom] (a : SchemeAction G M),
      (∀ x : point K ⟶ M, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ L : LineBundle M.left, L.IsAmple →
    ∀ (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
      [TopologicalSpace.NoetherianSpace (Spec (.of R))] (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (x : X) (g : Spec (.of R) ⟶ X)
      (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙
        fiber ℓ (Spec (.of R)) (closedPoint R)), capSections.PreservesTensors θ →
    ∀ (H A : Db ℓ X) (c : H ⊗ A ⟶ A)
      (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H))
      (e : stalk ℓ (Spec (.of R)) (closedPoint R) (-1) ≅ pull ℓ h ⋙ pointDbGrade ℓ K (-1))
      (l : fiberHomologyComplex ℓ G.X d ⟶ (pull ℓ h).obj ((pull ℓ g).obj H)),
    let F := PadicAlgCl ℓ
    let V := (fiberHomology ℓ G.X d 1 : Type (u+1))
    let T := stalkSpace ℓ H x (-1)
    let j := geometricCapMap ℓ g θ h e H l
    let B := (pull ℓ h).obj ((pull ℓ g).obj A)
    ∀ (p : T →ₗ[F] V), IsRadicalProjection ω x p → Function.Bijective (p.comp j) →
      RealizesActionTrace ℓ (l ▷ B ≫ pullCapAction ℓ h (pullCapAction ℓ g c)) d a →
      Module.Finite F V ∧ Module.finrank F V = 2 * d ∧
      ∃ q : T →ₗ[F] V, IsRadicalProjection ω x q ∧ HasCapProductModel c x q

end Langlands.Ngo.Support
