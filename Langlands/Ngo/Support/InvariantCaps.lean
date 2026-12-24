import Langlands.Ngo.Support.ClosedCapClass
import Langlands.Ngo.Support.GeometricCaps
import Mathlib.RepresentationTheory.Invariants

/-! # Product comparisons by finite group invariants over the geometric field -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum TensorProduct
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- On the geometric fibre alone, identify cohomology with the invariants
of a product. The first factor operators commute with the group action
and arise on the invariant subspace from geometric cap classes. -/
def InvariantCapComparison (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K ≠ ℓ)] {H A : Db ℓ (point K).left} (c : H ⊗ A ⟶ A)
    {V P : Type (u+1)} [AddCommGroup P] [Module (PadicAlgCl ℓ) P]
    (D : V → Module.End (PadicAlgCl ℓ) P) : Prop :=
  let F := PadicAlgCl ℓ
  let B := fun m => ((pointDbGrade ℓ K m).obj A : Type (u+1))
  ∃ (E : Type (u+1)) (_ : AddCommGroup E) (_ : Module F E) (_ : Module.Finite F E)
    (Γ : Type u) (_ : Group Γ) (_ : Fintype Γ) (ρ : Representation F Γ (P ⊗[F] E))
    (s : pointTotal ℓ K A ≃ₗ[F] ρ.invariants),
    (∀ (γ : Γ) (v : V) z, ρ γ ((D v).rTensor E z) = (D v).rTensor E (ρ γ z)) ∧
    ∀ v : V, ∃ a : (𝟙_ (Db ℓ (point K).left)) ⟦(1 : ℤ)⟧ ⟶ H,
      ∀ (m : ℤ) (z : B m),
        (s (DirectSum.of B (m - 1) (pointCapMap ℓ K (capGenerator ℓ c a) m z))).val =
          (D v).rTensor E (s (DirectSum.of B m z)).val

/-- Averaging supplies the product retraction, and pullback to the closed
geometric point lifts all the classes in the comparison. -/
def InvariantCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (K : Type u) [Field K]
    [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (H A : Db ℓ (Spec (.of R))) (c : H ⊗ A ⟶ A)
      (V P : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
      [AddCommGroup P] [Module (PadicAlgCl ℓ) P] [Module.Finite (PadicAlgCl ℓ) P]
      [Module (ExteriorAlgebra (PadicAlgCl ℓ) V) P]
      [IsScalarTower (PadicAlgCl ℓ) (ExteriorAlgebra (PadicAlgCl ℓ) V) P]
      [Module.Free (ExteriorAlgebra (PadicAlgCl ℓ) V) P] (D : V → Module.End (PadicAlgCl ℓ) P),
      (∀ v x, D v x = ExteriorAlgebra.ι (PadicAlgCl ℓ) v • x) →
      InvariantCapComparison ℓ (pullCapAction ℓ h c) D → GeometricCapProduct ℓ h c V

end Langlands.Ngo.Support
