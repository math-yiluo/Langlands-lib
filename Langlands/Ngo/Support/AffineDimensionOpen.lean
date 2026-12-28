import Langlands.Ngo.Support.DeltaRegularity
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Closed points attaining the generic affine dimension -/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace Langlands.Ngo.Support

open AbelianScheme

/-- The upper bounds on the affine dimension define open sets. On an
irreducible closed support the generic value is the minimum, attained by
a rational closed point in every neighbourhood of the generic point when
the base is locally of finite type over an algebraically closed field. -/
def AffineDimensionOpenStatement : Prop :=
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S) (d : ℕ), SmoothOfRelativeDimension d P.X.hom →
    (∀ n : ℕ, IsOpen {s : S | ∃ t : ℕ, HasAffineDimensionAt P s t ∧ t ≤ n}) ∧
    AffineDimensionSpecializes P ∧
    ∀ (Z : Set S) (x : S), IsGenericPoint x Z → ∀ δ : ℕ, HasAffineDimensionAt P x δ →
      HasMinimumAffineDimension P Z δ ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : S ⟶ Spec (.of K)) [LocallyOfFiniteType p]
        (U : Set S), IsOpen U → x ∈ U →
        ∃ r : Spec (.of K) ⟶ S, r ≫ p = 𝟙 _ ∧
          let y := r (closedPoint K)
          IsClosed ({y} : Set S) ∧ y ∈ Z ∩ U ∧ HasAffineDimensionAt P y δ

end Langlands.Ngo.Support
