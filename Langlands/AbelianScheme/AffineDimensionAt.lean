import Langlands.AbelianScheme.GeometricChevalley
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.RelativeIdentityComponent

/-! # Affine dimension at a point of the base of a smooth group scheme -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The affine dimension of the neutral geometric fibre above `s`. -/
def HasAffineDimensionAt {S : Scheme.{u}} (P : CommGroupScheme S) (s : S) (δ : ℕ) : Prop :=
  ∃ (H : CommGroupScheme S) (i : H ⟶ P),
    GroupScheme.IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i) ∧
      HasAffineDimension ((CommGroupScheme.baseChange (GroupScheme.geometricPoint S s)).obj H) δ

/-- For a smooth commutative group of relative dimension `d`, the affine
dimension is well defined and bounded by `d`. It may be computed on any
relative identity component, and is unchanged by arbitrary base change. -/
def AffineDimensionAtStatement : Prop :=
  ∀ (S : Scheme.{u}) (P : CommGroupScheme S) (d : ℕ), SmoothOfRelativeDimension d P.X.hom →
    (∀ s : S, ∃! δ : ℕ, HasAffineDimensionAt P s δ) ∧
    (∀ (s : S) (δ : ℕ), HasAffineDimensionAt P s δ → δ ≤ d) ∧
    (∀ (H : CommGroupScheme S) (i : H ⟶ P),
      GroupScheme.IsRelativeIdentityComponent P.toGrp (CommGroupScheme.groupHom i) →
      ∀ (s : S) (δ : ℕ), HasAffineDimensionAt P s δ ↔
        HasAffineDimension ((CommGroupScheme.baseChange (GroupScheme.geometricPoint S s)).obj H) δ) ∧
    ∀ (T : Scheme.{u}) (b : T ⟶ S) (t : T) (δ : ℕ),
      HasAffineDimensionAt ((CommGroupScheme.baseChange b).obj P) t δ ↔
        HasAffineDimensionAt P (b t) δ

end Langlands.AbelianScheme
