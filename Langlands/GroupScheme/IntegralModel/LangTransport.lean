import Langlands.GroupScheme.IntegralModel.BaseChangePoints
import Langlands.GroupTheory.LangFixedOrbit

/-! Lang equations in an extended integral subgroup of the generic fibre. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison Langlands.GroupTheory

/-- Transport the Lang equation for an affine model to the integral subgroup of
its generic fibre, reversing Frobenius. The test algebra `B` identifies with
the extended integer ring `A` via `e`. -/
def LangTransportStatement : Prop :=
  ∀ {R K : Type u} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
    (A L : Type u) [CommRing A] [IsDomain A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
    {B : Type u} [CommRing B] [Algebra R B]
    (e : B ≃ₐ[R] A) (σ : B ≃ₐ[R] B) (τ : L ≃ₐ[K] L),
    (∀ b, τ (algebraMap A L (e (σ b))) = algebraMap A L (e b)) →
    let α : Monoid.End (Lie.AffinePoints M.group B) := Lie.affineMap M.group σ.toAlgHom
    ∀ n : ℕ, LangSurjective (α ^ n : Monoid.End (Lie.AffinePoints M.group B)) →
    ∀ a ∈ (M.baseChange A L).integralPoints,
      ∃ b ∈ (M.baseChange A L).integralPoints, a * (rationalConjugate K L G τ)^[n] b = b

end Langlands.GroupScheme.IntegralModel
