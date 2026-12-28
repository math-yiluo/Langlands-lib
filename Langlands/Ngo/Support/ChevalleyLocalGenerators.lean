import Langlands.Ngo.Support.LocalProperGenerators
import Langlands.AbelianScheme.AffineDimensionAt
import Langlands.GroupScheme.AffineStabilizers

/-! # Equivariant local cap generators of Chevalley rank -/


noncomputable section

universe u v

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Ngo.Nonstandard Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

set_option maxHeartbeats 1800000

/-- The relative action gives an automorphism on the pulled-back compact
image. At a rational point of affine dimension `δ`, degree one homology
of an abelian variety of dimension `d - δ` acts freely through its exterior
algebra, with equivariant local lifts. -/
def ChevalleyLocalGeneratorsStatement : Prop :=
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
    ∀ (r : point K ⟶ S) (δ : ℕ),
    let x := r.left (closedPoint K)
    let M := (Over.pullback r.left).obj Y
    AbelianScheme.HasAffineDimensionAt P x δ →
    ∀ L : LineBundle M.left, L.IsAmple →
    (∀ B : AbelianScheme (Spec (.of K)), B.HasRelativeDimension (d - δ) →
      ∀ D : LineBundle B.X.left, D.IsAmple →
        ∃ s : CupTwistIso ℓ B.X, cupChernPower ℓ B.X s D (d - δ) ≠ 0) →
    ∀ (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
      [TopologicalSpace.NoetherianSpace (Spec (.of R))] (y : Spec (.of R) ⟶ S.left)
      (w : (point K).left ⟶ Spec (.of R)), w ≫ y = r.left → y (closedPoint R) = x →
    (fiber ℓ S.left x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) y ⋙
      fiber ℓ (Spec (.of R)) (closedPoint R)) →
    (IsOpenImmersion y ∨ ∃ hy : PreservesHeart ℓ y, PreservesSimpleBoundary ℓ y hy) →
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) w ⋙ fieldFiber K ℓ) →
    ∃ B : AbelianScheme (Spec (.of K)), B.HasRelativeDimension (d - δ) ∧
    ∀ (Γ : Type v) (φ : Γ → End A),
    (∀ t, b ≫ U.map (φ t).asHom = U.map (φ t).asHom ≫ b) →
    let C := PadicAlgCl ℓ
    let V := (fiberHomology ℓ B.X (d - δ) 1 : Type _)
    let E := ExteriorAlgebra C V
    let T := stalkTotal ℓ A x
    Module.Finite C V ∧ Module.finrank C V = 2 * (d - δ) ∧ Module.Finite C T ∧
      ∃ _ : Module E T, IsScalarTower C E T ∧ Module.Free E T ∧
        IsCapProduct ℓ A x V ∧ HasEquivariantCaps ℓ φ x V

end Langlands.Ngo.Support
