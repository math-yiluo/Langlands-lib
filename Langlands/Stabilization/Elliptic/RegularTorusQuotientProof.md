# Proof of the torus quotient statement

`Langlands.Stabilization.Elliptic.regularTorusQuotient` proves
`RegularTorusQuotientStatement`. Let `G` be a connected reductive group over a
number field `F` with simply connected derived subgroup, given with the data
`a : Choice F G`. These data are the derived subgroup, its simply connected
cover and a maximal torus `T`.

The proof is split in two. `TrivialFibreStatement` is the trivial-fibre clause
for any affine torus `D` and any fppf quotient `q : G ⟶ D` by the derived
subgroup. `regularTorusQuotient_of_trivialFibre` derives the full statement
from it, and `trivialFibre` proves it.

## The quotient and its cocharacters

`cocenterQuotientExistence` gives an affine torus `D` and an fppf quotient
`q : G ⟶ D` by the derived subgroup. These form a `Cocenter F G`. The map `p`
is the restriction `T ⟶ G ⟶ D`. Over `E = AlgebraicClosure F` the torus `T`
splits, by `SplittingAssembly.isSplit_of_isSepClosed_of_prerequisites` and
`IsTorus.baseChange_of_isAlgebraic`. Then `cocenterCocharacterEquiv` gives the
isomorphism `X_*(T)/im X_*(T_1) ≃ X_*(D)`, and
`cocenterCocharacterEquiv_projection` says that on classes of cocharacters of
`T` it is the map induced by `p`. That is the required compatibility with `p`.
Galois equivariance is checked on classes of cocharacters `ν` of `T`. It
follows from the same compatibility together with `geometricCocharacterMap_galois`,
which says that the map of cocharacters induced by a homomorphism of tori
commutes with the Galois action.

## The trivial fibre

`trivialFibre` first collects the hypotheses of
`Cocycle.isTrivial_of_isTrivial_map_torus` (module
`Langlands.GroupScheme.Rational.DerivedQuotientHasseKernel`):

- `G` is smooth and affine because it is connected reductive.
- `q` is smooth by `IsFppfQuotient.smooth_of_smooth_kernel`, since the derived
  subgroup is simply connected, hence semisimple and smooth, and represents
  the range of its inclusion. `q` is surjective as an fppf quotient.
- The kernel of `q` is isomorphic to the derived subgroup by
  `IsFppfQuotient.kernelIso`, hence simply connected by
  `IsSimplyConnected.of_iso`.
- `T ⟶ D` is surjective by
  `IsDerivedSubgroup.surjective_comp_of_surjective_product`. Its input is
  `derivedMaximalTorusProductSurjectivity`, by which the product map from the
  derived subgroup and `T` to `G` is surjective.

A class of `NumberFieldHasseKernel F G` is represented by a locally trivial
cocycle `ξ` on the algebraic-closure cover. By
`NumberFieldHasseKernel.map_mk` and `NumberFieldHasseKernel.mk_eq_trivial_iff`,
the hypothesis says that `ξ.map q` is trivial and the conclusion says that `ξ`
is trivial. That is the conclusion of
`Cocycle.isTrivial_of_isTrivial_map_torus` applied to `T ⟶ G` and `q`. That
theorem combines real approximation on the torus `D` with the Hasse principle
for the simply connected kernel, at the real places of `F`.
