import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension

/-! # Descent of Lie lattices along a coefficient square: the statement

Let `R` be a domain with fraction field `K`, `G` an affine group over `K` and `𝒢` an integral
model of `G` over `R`. Let `A` be a domain with fraction field `L`, with compatible maps
`R → A` and `K → L`, such that an element of `K` whose image in `L` lies in `A` already lies in
`R`. The statement `LieLatticeDescentStatement` asserts that a vector `Y ∈ Lie(G)` lies in the
Lie lattice `Lie(𝒢)` as soon as its base change `Y_L ∈ Lie(G_L)` lies in the Lie lattice of the
base-changed model `𝒢_A`. Together with `IntegralModel.baseChangeMap_mem_lieLattice` it says
that `Lie(𝒢)` is the inverse image of `Lie(𝒢_A)` under `Lie(G) → Lie(G_L)`.
-/

universe u

open AlgebraicGeometry

namespace Langlands.GroupScheme.IntegralModel

/-- **Descent of Lie lattices along a coefficient square.** Let `R → A` be a map of domains
with fraction fields `K → L`, the square `R → A → L`, `R → K → L` commuting, such that every
`x ∈ K` whose image in `L` lies in the image of `A` lies in the image of `R`. For an integral
model `M` over `R` of an affine group `G` over `K` and `Y ∈ Lie(G)`, if the base change
`GenericLie.baseChangeMap R A L G Y ∈ Lie(G_L)` lies in the Lie lattice of `M.baseChange A L`,
then `Y` lies in the Lie lattice of `M`. -/
def LieLatticeDescentStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (M : IntegralModel R K G)
    (A L : Type u) [CommRing A] [IsDomain A] [Field L]
    [Algebra R A] [Algebra A L] [IsFractionRing A L]
    [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L],
    (∀ x : K, algebraMap K L x ∈ Set.range (algebraMap A L) →
      x ∈ Set.range (algebraMap R K)) →
    ∀ Y : GenericLie R G,
      GenericLie.baseChangeMap R A L G Y ∈ (M.baseChange A L).lieLattice → Y ∈ M.lieLattice

end Langlands.GroupScheme.IntegralModel
