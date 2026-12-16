import Langlands.AbelianScheme.AffineDimensionAt
import Langlands.AlgebraicGeometry.SchemeCodimension

/-! # The affine dimension strata and δ-regularity -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped ENat

namespace Langlands.Ngo.Support

open AbelianScheme Langlands.AlgebraicGeometry

/-- The stratum of affine dimension `δ`, as a locus in the base. -/
def affineDimensionStratum {S : Scheme.{u}} (P : CommGroupScheme S) (δ : ℕ) : Set S :=
  {s | HasAffineDimensionAt P s δ}

/-- `δ` is the minimum affine dimension of `P` on `Z`. -/
def HasMinimumAffineDimension {S : Scheme.{u}} (P : CommGroupScheme S)
    (Z : Set S) (δ : ℕ) : Prop :=
  (∃ s ∈ Z, HasAffineDimensionAt P s δ) ∧
    ∀ s ∈ Z, ∀ ε : ℕ, HasAffineDimensionAt P s ε → δ ≤ ε

/-- Ngô's δ-regularity condition on the strata of a smooth commutative group. -/
def IsDeltaRegular {S : Scheme.{u}} (P : CommGroupScheme S) : Prop :=
  ∀ δ : ℕ, (δ : ℕ∞) ≤ schemeCodim (affineDimensionStratum P δ)

/-- Affine dimension can only increase on specialization. -/
def AffineDimensionSpecializes {S : Scheme.{u}} (P : CommGroupScheme S) : Prop :=
  ∀ (s t : S), s ⤳ t → ∀ δ ε : ℕ, HasAffineDimensionAt P s δ →
    HasAffineDimensionAt P t ε → δ ≤ ε

/-- Pointwise criterion, minimum bound, flat pullback and generic vanishing.
The converse using minima on irreducible closed subsets uses specialization. -/
def DeltaRegularityStatement : Prop :=
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S) (d : ℕ), SmoothOfRelativeDimension d P.X.hom →
    (∀ Z : Set S, Z.Nonempty → ∃! δ : ℕ, HasMinimumAffineDimension P Z δ) ∧
    (IsDeltaRegular P ↔ ∀ (s : S) (δ : ℕ), HasAffineDimensionAt P s δ →
      (δ : ℕ∞) ≤ Order.coheight s) ∧
    (IsDeltaRegular P → ∀ (Z : Set S) (δ : ℕ), HasMinimumAffineDimension P Z δ →
      (δ : ℕ∞) ≤ schemeCodim Z) ∧
    (IsDeltaRegular P → ∀ (T : Scheme.{u}) (b : T ⟶ S) [Flat b],
      IsDeltaRegular ((CommGroupScheme.baseChange b).obj P)) ∧
    (IsDeltaRegular P → ∀ s : S, IsMax s → HasAffineDimensionAt P s 0) ∧
    (AffineDimensionSpecializes P →
      (∀ (Z : Set S) (s : S), IsGenericPoint s Z → ∀ δ : ℕ,
        HasMinimumAffineDimension P Z δ ↔ HasAffineDimensionAt P s δ) ∧
      (IsDeltaRegular P ↔ ∀ Z : Set S, IsClosed Z → IsIrreducible Z →
        ∀ δ : ℕ, HasMinimumAffineDimension P Z δ → (δ : ℕ∞) ≤ schemeCodim Z))

end Langlands.Ngo.Support
