import Langlands.Representation.Jacquet.Localization
import Mathlib.RepresentationTheory.Semisimple

/-! # Simultaneous interpolation from unipotent coinvariants -/

namespace Langlands.Jacquet

universe uK uG uV uI

/-- In a semisimple representation detected by translates of a subgroup-invariant
functional, simultaneous interpolation on a finite tuple can be tested after
passing to the subgroup coinvariants, separately for each translate of the target. -/
def SemisimpleDensity : Prop :=
  ∀ {K : Type uK} [Field K] {G : Type uG} [Group G]
    {V : Type uV} [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (U : Subgroup G) (ℓ : V →ₗ[K] K),
    Representation.IsSemisimpleRepresentation ρ →
    (∀ (u : U) (v : V), ℓ (ρ u v) = ℓ v) →
    (∀ v, (∀ g, ℓ (ρ g v) = 0) → v = 0) →
    ∀ {ι : Type uI} [Finite ι] (x y : ι → V),
    (∀ g : G, ∃ c : MonoidAlgebra K G, ∀ i,
      ρ g (y i) - ρ.asAlgebraHom c (x i) ∈ Localization.relations ρ U 1) →
    ∃ c : MonoidAlgebra K G, ∀ i, ρ.asAlgebraHom c (x i) = y i

end Langlands.Jacquet
