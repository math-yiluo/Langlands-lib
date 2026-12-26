import Langlands.Ngo.Support.CupTensor
import Langlands.Ngo.Support.CupAlgebra
import Mathlib.RepresentationTheory.Invariants
import WeilConjectures.SixFunctors.ProEtale.GaloisCoverTrace

/-! # Total cohomology of finite étale quotients of proper products -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped TensorProduct
open Langlands.Ngo.Counting

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

/-- The external comparison uses the proper cohomology identifications
on all three spaces and the two given projections in the indicated order. -/
def IsCompactExternal (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {X Y Z : Over (Spec (.of K))} [IsProper X.hom] [IsProper Y.hom] [IsProper Z.hom]
    (p : Z ⟶ X) (q : Z ⟶ Y)
    (e : (compactTotal ℓ X ⊗[PadicAlgCl ℓ] compactTotal ℓ Y) ≃ₗ[PadicAlgCl ℓ] compactTotal ℓ Z) :
    Prop :=
  ∀ x y, properTotalEquiv ℓ Z (e (x ⊗ₜ[PadicAlgCl ℓ] y)) =
    cupPullback ℓ p (properTotalEquiv ℓ X x) * cupPullback ℓ q (properTotalEquiv ℓ Y y)

/-- Proper pullback to a product cover, in external cup coordinates,
is an isomorphism onto the fixed subspace. Factorwise transformations
act by the tensor of their pullbacks. -/
def ProductCoverStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    (X Y Z : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom] [IsProper Z.hom]
    (p : Z ⟶ X) (q : Z ⟶ Y), IsPullback p q (toPoint X) (toPoint Y) →
    let F := PadicAlgCl ℓ
    let T := compactTotal ℓ X ⊗[F] compactTotal ℓ Y
    ∃ e : T ≃ₗ[F] compactTotal ℓ Z, IsCompactExternal ℓ p q e ∧
      ∀ (M : Over (Spec (.of K))) [LocallyOfFiniteType M.hom] [QuasiCompact M.hom]
        [IsSeparated M.hom] (r : Z ⟶ M) [IsFinite r.left] [Etale r.left] [Surjective r.left]
        (Γ : Type u) [Group Γ] [Fintype Γ] (a : Γ → (Z ≅ Z)),
        (∀ g, (a g).hom ≫ r = r) → (∀ g h, (a g).hom ≫ (a h).hom = (a (g * h)).hom) →
        ProEtale.IsGaloisAction r.left (fun g => (a g).hom.left) →
        ∃ (ρ : Representation F Γ T) (s : compactTotal ℓ M ≃ₗ[F] ρ.invariants),
          (∀ v, e (s v).val = compactTotalMap ℓ r v) ∧
          (∀ g z, e (ρ g z) = compactTotalMap ℓ (a g).hom (e z)) ∧
          ∀ (g : Γ) (b : X ⟶ X) (c : Y ⟶ Y) [IsProper b.left] [IsProper c.left],
            (a g).hom ≫ p = p ≫ b → (a g).hom ≫ q = q ≫ c →
            ∀ x y, ρ g (x ⊗ₜ[F] y) = compactTotalMap ℓ b x ⊗ₜ[F] compactTotalMap ℓ c y

end Langlands.Ngo.Support
