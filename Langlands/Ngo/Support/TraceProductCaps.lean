import Langlands.Ngo.Support.GroupTraceAction
import Langlands.Ngo.Support.InvariantCaps

/-! # Local cap products from geometric products with translations -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.MonObj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse Langlands.CategoryTheory Langlands.Ngo.Counting
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- On the field, the finite group acts by translations on the group factor.
Each operator on that factor is realized on the invariants by a cap class. -/
def TranslationCapComparison (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {H A : Db ℓ (point K).left} (c : H ⊗ A ⟶ A)
    (G : GroupScheme (Spec (.of K))) [IsProper G.X.hom] (d : ℕ)
    (D : fiberHomology ℓ G.X d 1 →ₗ[PadicAlgCl ℓ] Module.End (PadicAlgCl ℓ) (compactTotal ℓ G.X)) :
    Prop :=
  let F := PadicAlgCl ℓ
  let P := compactTotal ℓ G.X
  let B := fun m => ((pointDbGrade ℓ K m).obj A : Type (u+1))
  ∃ (E : Type (u+1)) (_ : AddCommGroup E) (_ : Module F E) (_ : Module.Finite F E)
    (Γ : Type u) (_ : Group Γ) (_ : Fintype Γ) (ρ : Representation F Γ (P ⊗[F] E))
    (s : pointTotal ℓ K A ≃ₗ[F] ρ.invariants),
    (∀ g : Γ, ∃ x : point K ⟶ G.X, let τ := (toPoint G.X ≫ x) * 𝟙 G.X
      ∃ (_ : IsProper τ.left) (b : Module.End F E),
        ∀ y z, ρ g (y ⊗ₜ[F] z) = (compactTotalMap ℓ τ y) ⊗ₜ[F] b z) ∧
    ∀ v : fiberHomology ℓ G.X d 1, ∃ a : (𝟙_ (Db ℓ (point K).left)) ⟦(1 : ℤ)⟧ ⟶ H,
      ∀ (m : ℤ) (z : B m),
        (s (DirectSum.of B (m - 1) (pointCapMap ℓ K (capGenerator ℓ c a) m z))).val =
          (D v).rTensor E (s (DirectSum.of B m z)).val

/-- A single choice of the multiplication trace operators works for all
local actions satisfying the geometric comparison with translations. -/
def TraceProductCapsStatement : Prop :=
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
    Module.Finite F W ∧ Module.finrank F W = 2 * d ∧
      ∃ D : W →ₗ[F] Module.End F P, IsGroupCapTrace ℓ G d p q D ∧
        ∀ (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
          [TopologicalSpace.NoetherianSpace (Spec (.of R))] (h : (point K).left ⟶ Spec (.of R)),
          (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
            upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
          ∀ (H A : Db ℓ (Spec (.of R))) (c : H ⊗ A ⟶ A),
            TranslationCapComparison ℓ (pullCapAction ℓ h c) G d D → GeometricCapProduct ℓ h c W

end Langlands.Ngo.Support
