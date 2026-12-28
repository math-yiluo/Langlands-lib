import Langlands.Ngo.Support.ActionBaseChange
import Langlands.Ngo.Support.GeometricCaps
import Langlands.Ngo.Support.FiberCapFreeness

/-! # Local equivariant generators via restriction of the action on a proper family -/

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

set_option maxHeartbeats 1200000

/-- A compatible action of an abelian variety on the projective fibre
with finite stabilizers gives local equivariant cap generators for the
family, assuming ample nonvanishing on the abelian variety. -/
def LocalProperGeneratorsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (S P X Z : Over (Spec (.of K)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsSeparated P.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ P) (q m : Z ⟶ X) (g : P ⟶ S) (f : X ⟶ S) [IsProper f.left]
    (sq : IsPullback p q g f) (sa : IsPullback p m g f)
    (d : ℕ) [SmoothOfRelativeDimension d g.left]
    (r : point K ⟶ S) (P₀ M : Over (Spec (.of K)))
    [LocallyOfFiniteType P₀.hom] [QuasiCompact P₀.hom] [IsSeparated P₀.hom] [IsProper M.hom]
    (h : P₀ ⟶ P) (t : M ⟶ X),
    IsPullback h (toPoint P₀) g r → IsPullback t (toPoint M) f r →
    ∀ (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
      [GeometricallyConnected G.X.hom] (e : ℕ) [SmoothOfRelativeDimension e G.X.hom]
      (l : G.X ⟶ P₀) (a : SchemeAction G M),
    (∀ D : LineBundle G.X.left, D.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s D e ≠ 0) →
    (∀ x : point K ⟶ M, IsFinite (Limits.pullback.snd (ActionStabilizer.stabProj a).left x.left)) →
    ∀ L : LineBundle M.left, L.IsAmple →
    (∀ (T : Over (Spec (.of K))) (u : T ⟶ G.X) (x : T ⟶ M) (z : T ⟶ Z),
      z ≫ p = u ≫ l ≫ h → z ≫ q = x ≫ t → z ≫ m = a.act u x ≫ t) →
    ∀ (x : S.left) (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
      [TopologicalSpace.NoetherianSpace (Spec (.of R))] (y : Spec (.of R) ⟶ S.left)
      (w : (point K).left ⟶ Spec (.of R)), w ≫ y = r.left → y (closedPoint R) = x →
    (fiber ℓ S.left x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) y ⋙
      fiber ℓ (Spec (.of R)) (closedPoint R)) →
    (IsOpenImmersion y ∨ ∃ hy : PreservesHeart ℓ y, PreservesSimpleBoundary ℓ y hy) →
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) w ⋙ fieldFiber K ℓ) →
    let A := relativeCompact ℓ f
    let U := boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g
    ∀ b : U.obj A ⟶ U.obj A, IsGeometricAction ℓ sq sa b →
    ∀ (Γ : Type v) (φ : Γ → End A),
    (∀ t, b ≫ U.map (φ t).asHom = U.map (φ t).asHom ≫ b) →
    let F := PadicAlgCl ℓ
    let V := (fiberHomology ℓ G.X e 1 : Type _)
    let E := ExteriorAlgebra F V
    let T := stalkTotal ℓ A x
    Module.Finite F V ∧ Module.finrank F V = 2 * e ∧ Module.Finite F T ∧
      ∃ _ : Module E T, IsScalarTower F E T ∧ Module.Free E T ∧
        IsCapProduct ℓ A x V ∧ HasEquivariantCaps ℓ φ x V

end Langlands.Ngo.Support
