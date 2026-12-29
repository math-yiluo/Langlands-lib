import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.GaloisPointRational
import Langlands.Galois.Local.SeparableInertiaDefinitions
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Comparing reductions of inertia-fixed sections -/

open AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.IntegralModel

open Langlands.LocalGalois.Separable GaloisPointComparison

/-- Suppose a subgroup of integral sections over the separable closure, after
conjugation, is Galois stable and fixed pointwise by inertia. There is a smooth
model over the base integers and a Frobenius-equivariant map to the geometric
points of its special fibre. Each reduction maps the kernel of the other to
elements killed by powers of the residue characteristic. -/
def GeometricReductionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (M : IntegralModel (sepClosureIntegers F) (SeparableClosure F)
      (baseChanged F (SeparableClosure F) G)) (a : Lie.AffinePoints G (SeparableClosure F))
    (A : Subgroup M.integralSections),
    let f := fun x : A => a⁻¹ *
      baseChangeCoeffEquiv F (SeparableClosure F) G (M.integralPointMap x.val) * a
    let γ := GaloisPoint.conjugate F (SeparableClosure F) G
    (∀ τ ∈ separableInertia F, ∀ x : A, γ τ (f x) = f x) →
    (∀ τ : Gal(SeparableClosure F/F), ∀ x : A, ∃ y : A, f y = γ τ (f x)) →
    ∀ σ : Gal(SeparableClosure F/F),
    (∀ z, separableResidueHom F σ z = z ^ Nat.card 𝓀[F]) →
    ∃ N : LocalFieldIntegralModel F G, N.IsSmooth ∧
      ∃ (ρ : A →* Lie.AffinePoints N.specialFibre (AlgebraicClosure 𝓀[F]))
        (φ : Gal(AlgebraicClosure 𝓀[F]/𝓀[F])),
        (∀ z, φ z = z ^ Nat.card 𝓀[F]) ∧
        (∀ x y : A, f y = γ σ (f x) →
          ρ y = GaloisPoint.conjugate 𝓀[F] (AlgebraicClosure 𝓀[F]) N.specialFibre φ (ρ x)) ∧
        (∀ x : A, M.reduction x.val = 1 → ∃ n : ℕ, ρ x ^ (ringChar 𝓀[F] ^ n) = 1) ∧
        (∀ x : A, ρ x = 1 → ∃ n : ℕ, M.reduction x.val ^ (ringChar 𝓀[F] ^ n) = 1)

end Langlands.GroupScheme.IntegralModel
