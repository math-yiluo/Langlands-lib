import Langlands.Ngo.Support.FiberCapFreeness

/-! # Translation and smooth trace on the abelian factor of a product -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The action of a degree one homology class is integration of its
external product with a cohomology class along group multiplication.
The Tate and trace comparisons use the same trivialization. -/
def IsGroupCapTrace (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ)
    {Z : Over (Spec (.of K))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
    [IsSeparated Z.hom] (p q : Z ⟶ G.X)
    (D : fiberHomology ℓ G.X d 1 →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (compactTotal ℓ G.X)) :
    Prop :=
  let W := (fiberHomology ℓ G.X d 1 : Type _)
  let V := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ p
  ∃ (t : CupTateIso ℓ G.X d (2 * d)) (e : compactGroup ℓ G.X (2 * d - 1) ≃ₗ[PadicAlgCl ℓ] W),
    IsFiberHomologyEquiv ℓ G.X d t 1 e ∧
    ∃ (_ : SmoothOfRelativeDimension d (toPoint G.X).left)
      (sq : IsPullback p (p * q) (toPoint G.X) (toPoint G.X)) (_ : IsProper (p * q).left)
      (_ : SmoothOfRelativeDimension d (p * q).left)
      (r : V.obj (boundedConstructibleTateTwist ℓ G.X d (2 * d)) ≅
        boundedConstructibleTateTwist ℓ Z d (2 * d)),
      IsCupTraceComparison ℓ p (p * q) sq d r ∧
      ∃ J, IsCupIntegral ℓ (p * q) d (pullTraceShift (Functor.Monoidal.εIso V).symm r t) J ∧
        ∀ v x, properTotalEquiv ℓ G.X (D v x) =
          J (cupPullback ℓ p (compactIncl ℓ G.X (2 * d - 1) (e.symm v)) *
            cupPullback ℓ q (properTotalEquiv ℓ G.X x))

/-- The homology has rank twice the dimension. Each translation acts
trivially on the total cohomology. The smooth trace generators make it
a free exterior module. -/
def GroupTraceActionStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
    [GeometricallyConnected G.X.hom] (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (Z : Over (Spec (.of K))) [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
      [IsSeparated Z.hom] (p q : Z ⟶ G.X), IsPullback p q (toPoint G.X) (toPoint G.X) →
    let W := (fiberHomology ℓ G.X d 1 : Type _)
    let F := PadicAlgCl ℓ
    let P := compactTotal ℓ G.X
    let A := ExteriorAlgebra F W
    Module.Finite F W ∧ Module.finrank F W = 2 * d ∧ Module.Finite F P ∧
      (∀ x : point K ⟶ G.X, let τ := (toPoint G.X ≫ x) * 𝟙 G.X
        ∃ _ : IsProper τ.left, ∀ z, compactTotalMap ℓ τ z = z) ∧
      ∃ D : W →ₗ[F] Module.End F P, IsGroupCapTrace ℓ G d p q D ∧
        ∃ _ : Module A P, IsScalarTower F A P ∧ Module.Free A P ∧
          ∀ v z, D v z = ExteriorAlgebra.ι F v • z

end Langlands.Ngo.Support
