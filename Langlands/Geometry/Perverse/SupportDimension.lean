import Langlands.Geometry.Perverse.SimpleSupport

/-! # Dimension of the closed support from a middle perverse bound -/

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- The nonzero locus is constructible. If cohomology starts in degree `b`
and the upper middle bound is `n`, its closure has dimension at most
`(n - b).toNat`. -/
def SupportDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]
    (X : Scheme.{u}) (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [QuasiCompact a]
    (K : Db ℓ X), Topology.IsConstructible (nonzeroLocus ℓ K) ∧
    ∀ (b n : ℤ), K.obj.IsGE b → le ℓ X n K →
      topologicalKrullDim (closedSupport ℓ K) ≤ ((n - b).toNat : ℕ∞)

end Langlands.Geometry.Perverse
