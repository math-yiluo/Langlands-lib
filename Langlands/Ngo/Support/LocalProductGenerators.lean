import Langlands.Ngo.Support.ProductShear
import Langlands.Ngo.Support.PointCapTransport

/-! # Exterior generators at a point with an equivariant product cover -/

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

/-- A homology morphism and an identification of the second complex
intertwine the action on the fibre with the shear cap on a covered space. -/
def HasCoveredShear (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {H A : Db ℓ (point K).left} (c : H ⊗ A ⟶ A)
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ) : Prop :=
  ∃ (M Z : Over (Spec (.of K))) (_ : IsProper M.hom) (_ : IsProper Z.hom)
    (a : SchemeAction G M) (p : Z ⟶ G.X) (q : Z ⟶ M)
    (sq : IsPullback p q (toPoint G.X) (toPoint M))
    (sa : IsPullback p (a.act p q) (toPoint G.X) (toPoint M))
    (b : fiberHomologyComplex ℓ G.X d ⊗ compactUnit ℓ M ⟶ compactUnit ℓ M)
    (l : fiberHomologyComplex ℓ G.X d ⟶ H) (i : A ≅ compactUnit ℓ M),
    HasTranslationCover a ∧ IsShearCap ℓ sq sa d b ∧
      l ▷ A ≫ c ≫ i.hom = fiberHomologyComplex ℓ G.X d ◁ i.hom ≫ b

/-- From the geometric product cover, the comparison on complexes and ample
nonvanishing, construct a free exterior action and local lifts of its
generators commuting with all the specified symmetries. -/
def LocalProductGeneratorsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (x : X)
    (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (g : Spec (.of R) ⟶ X),
    g (closedPoint R) = x →
    (fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙
      fiber ℓ (Spec (.of R)) (closedPoint R)) →
    (IsOpenImmersion g ∨ ∃ hg : PreservesHeart ℓ g, PreservesSimpleBoundary ℓ g hg) →
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
      (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (G : GroupScheme (Spec (.of K))) [IsCommMonObj G.X] [IsProper G.X.hom]
      [GeometricallyConnected G.X.hom] (d : ℕ) [SmoothOfRelativeDimension d G.X.hom],
    (∀ M : LineBundle G.X.left, M.IsAmple →
      ∃ s : CupTwistIso ℓ G.X, cupChernPower ℓ G.X s M d ≠ 0) →
    ∀ (H A : Db ℓ X) (c : H ⊗ A ⟶ A) (Γ : Type v) (φ : Γ → End A),
    (∀ t, c ≫ (φ t).asHom = H ◁ (φ t).asHom ≫ c) →
    HasCoveredShear ℓ (pullCapAction ℓ h (pullCapAction ℓ g c)) G d →
    let F := PadicAlgCl ℓ
    let V := (fiberHomology ℓ G.X d 1 : Type _)
    let E := ExteriorAlgebra F V
    let T := stalkTotal ℓ A x
    Module.Finite F V ∧ Module.finrank F V = 2 * d ∧ Module.Finite F T ∧
      ∃ _ : Module E T, IsScalarTower F E T ∧ Module.Free E T ∧
        IsCapProduct ℓ A x V ∧ HasEquivariantCaps ℓ φ x V

end Langlands.Ngo.Support
