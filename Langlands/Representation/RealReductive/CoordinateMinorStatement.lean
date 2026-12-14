import Langlands.LinearAlgebra.WeightedBasisFiltration

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- Principal minor written as an ambient determinant by retaining identity
columns outside the specified coordinates. -/
noncomputable def coordinateMinor {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
    [Module K V] {ι : Type w} [Fintype ι] (b : Basis ι K V) (p : ι → Prop)
    (T : Module.End K V) : K :=
  LinearMap.det (1 + (T - 1) * proj b p)

/-- Multiplication and extension by a single coordinate for principal minors
on an invariant coordinate subspace. -/
def CoordinateMinorStatement (K : Type u) [Field K] (V : Type v) [AddCommGroup V]
    [Module K V] (ι : Type w) [Fintype ι] : Prop :=
  ∀ (b : Basis ι K V) (p : ι → Prop) (T : Module.End K V),
    (∀ y ∈ supp b p, T y ∈ supp b p) →
    (∀ S : Module.End K V, coordinateMinor b p (S * T) =
      coordinateMinor b p S * coordinateMinor b p T) ∧
    ∀ i, ¬p i → ∀ a : K, T (b i) - a • b i ∈ supp b p →
      ∀ q : ι → Prop, (∀ j, q j ↔ p j ∨ j = i) →
        coordinateMinor b q T = a * coordinateMinor b p T

end Langlands.RealReductive
