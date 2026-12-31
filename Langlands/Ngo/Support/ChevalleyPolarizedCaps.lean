import Langlands.Ngo.Support.TraceHomologyComplement
import Langlands.Ngo.Support.ProperPolarizedCaps
import Langlands.Ngo.Support.ActionFiberDiagram
import Langlands.AbelianScheme.ChevalleyFiberAction
import Langlands.GroupScheme.AffineStabilizers

/-! # Polarized cap product model from a Chevalley quotient -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

set_option maxHeartbeats 1800000

/-- The action of the neutral group yields a cap product model on the
radical quotient at a point with a specified Chevalley projection. -/
def ChevalleyPolarizedCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (P : CommGroupScheme S.left) (Y W : Over S.left) (a : SchemeAction P.toGrp Y)
    (p : W ⟶ P.X) (q : W ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d P.X.hom]
    [QuasiCompact P.X.hom] [IsSeparated P.X.hom] [IsProper Y.hom],
    a.HasAffineStabilizers → IsPullback p.left q.left P.X.hom Y.hom →
    let F := Over.map S.hom
    let g := relativeStructure S P.X
    let f := relativeStructure S Y
    let m := F.map (a.act p q)
    letI : Smooth P.X.hom := SmoothOfRelativeDimension.smooth d P.X.hom
    letI : LocallyOfFiniteType (F.obj P.X).hom :=
      inferInstanceAs (LocallyOfFiniteType (P.X.hom ≫ S.hom))
    letI : QuasiCompact (F.obj P.X).hom := inferInstanceAs (QuasiCompact (P.X.hom ≫ S.hom))
    letI : IsSeparated (F.obj P.X).hom := inferInstanceAs (IsSeparated (P.X.hom ≫ S.hom))
    letI : LocallyOfFiniteType (F.obj Y).hom :=
      inferInstanceAs (LocallyOfFiniteType (Y.hom ≫ S.hom))
    letI : QuasiCompact (F.obj Y).hom := inferInstanceAs (QuasiCompact (Y.hom ≫ S.hom))
    letI : IsSeparated (F.obj Y).hom := inferInstanceAs (IsSeparated (Y.hom ≫ S.hom))
    letI : IsProper f.left := inferInstanceAs (IsProper Y.hom)
    ∀ [LocallyOfFiniteType (F.obj W).hom] [QuasiCompact (F.obj W).hom] [IsSeparated (F.obj W).hom],
    let A := relativeCompact ℓ f
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∃ (sq : IsPullback (F.map p) (F.map q) g f) (sa : IsPullback (F.map p) m g f)
      (b : U.obj A ⟶ U.obj A), IsGeometricAction ℓ sq sa b ∧ IsIso b ∧
    ∀ r : point K ⟶ S,
    let x := r.left (closedPoint K)
    let M := (Over.pullback r.left).obj Y
    let P₀ := (CommGroupScheme.baseChange r.left).obj P
    letI : LocallyOfFiniteType P₀.X.hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd P.X.hom r.left))
    letI : QuasiCompact P₀.X.hom := inferInstanceAs (QuasiCompact (Limits.pullback.snd P.X.hom r.left))
    letI : IsSeparated P₀.X.hom := inferInstanceAs (IsSeparated (Limits.pullback.snd P.X.hom r.left))
    ∀ [GeometricallyConnected P₀.X.hom] (B : AbelianScheme (Spec (.of K))) (e : ℕ)
      (π : P₀ ⟶ B.toCommGroupScheme), B.HasRelativeDimension e →
      AbelianScheme.IsGeometricChevalleyQuotient P₀ B π →
    (∀ D : LineBundle B.X.left, D.IsAmple →
      ∃ s : CupTwistIso ℓ B.X, cupChernPower ℓ B.X s D e ≠ 0) →
    ∀ L : LineBundle M.left, L.IsAmple →
    ∀ (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
      [TopologicalSpace.NoetherianSpace (Spec (.of R))] (y : Spec (.of R) ⟶ S.left)
      (w : (point K).left ⟶ Spec (.of R)) (hw : w ≫ y = r.left)
      (θ : fiber ℓ S.left x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) y ⋙
        fiber ℓ (Spec (.of R)) (closedPoint R)), capSections.PreservesTensors θ →
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) w ⋙ fieldFiber K ℓ) →
    ∀ E : stalk ℓ (Spec (.of R)) (closedPoint R) (-1) ≅ pull ℓ w ⋙ pointDbGrade ℓ K (-1),
    let H := relativeHomology ℓ g d
    ∀ (ω : CondensedQbarPairing ℓ S.left ((ordinary ℓ S.left (-1)).obj H)),
      (∃ sg : IsPullback (actionFiberInclusion r P.X) (toPoint P₀.X) g r,
        HasTraceRadical ℓ (P₀ := P₀.X) sg d e π.toMul.hom.hom hw θ E ω) →
      let C := PadicAlgCl ℓ
      let V := (fiberHomology ℓ B.X e 1 : Type (u+1))
      Module.Finite C V ∧ Module.finrank C V = 2 * e ∧
        ∃ t : stalkSpace ℓ H x (-1) →ₗ[C] V, IsRadicalProjection ω x t ∧
          HasCapProductModel (actionIntegral ℓ g d b) x t

end Langlands.Ngo.Support
