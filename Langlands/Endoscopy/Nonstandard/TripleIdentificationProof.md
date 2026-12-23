# Uniqueness of the centralizer identifications of a nonstandard triple: proof

`Langlands.Endoscopy.Nonstandard.identifiesCentralizersUnique` proves
`IdentifiesCentralizersUniqueStatement` (module
`Langlands.Endoscopy.Nonstandard.TripleIdentification`): for a nonstandard triple
`T : LeviTriple A B` with geometric field `K` of characteristic zero, a regular
toral point `X`, and rational Lie vectors `Y` of `A` and `Z` of `B`, any two
linear isomorphisms `e`, `e'` satisfying `T.IdentifiesCentralizers X Y Z` are
equal.

## Toral vectors determine toral points

`vec_injective` shows that `vec A.pin` is injective on toral points. Base change
of Lie kernels (`Lie.kernelBaseChangeLinearEquiv`) is injective, so two points
with the same vector have the same toral vector `toralVector` of their torus
tangents `tangent A.pin X`. The torus inclusion of the split pinning is a
monomorphism (it is part of `isMaximalTorus`), so the two tangents are equal.
Then `coord_tangent` recovers each character value of a toral point from its
tangent, so the two points agree.

`adjoint_injective` shows that the adjoint action of a `K`-point is injective,
because the adjoint action of the inverse point is a left inverse.

## The quotient of two conjugators fixes the torus

`adjoint_vec_of_atTorus` takes a regular toral point `X` and two conjugators `g`,
`g'` with `AtTorus A g Y X` and `AtTorus A g' Y X`. It shows that `g' * g⁻¹`
fixes the vector of every toral point `W`.

1. Since both conjugators move `Y` to `vec A.pin X`, the point `g' * g⁻¹`
   fixes `vec A.pin X`.
2. Let `c₀` be the preimage of `g' * g⁻¹` under the base-change equivalence of
   points (`Lie.affineBaseChangeEquiv`). By `Lie.kernelBaseChangeLinearEquiv_adjoint`,
   `c₀` fixes the toral vector of `tangent A.pin X`.
3. `RegularToralStabilizerProof.exists_tangent_unit` gives a point `x` of the
   torus algebra at which `tangent A.pin X` is a toral tangent and the root
   discriminant is a unit (this uses `ToralRegular X`).
   `RegularToralStabilizerProof.weyl_unit` shows that the order of the Weyl
   group is a unit in `K`. With these, `GeometricLie.mem_range_of_toralVector_fixed`
   shows that `c₀` lies in the image of the pinned torus.
4. A point of the torus fixes every toral vector (`Ngo.toralVector_fixed`). So
   `c₀` fixes the toral vector of `tangent A.pin W`, and base change turns this
   into the claim for `g' * g⁻¹` and `vec A.pin W`.

## The toral points and directions agree

`atTorus_unique`: if `g` moves a rational direction `V` to the vector of `U`
and `g'` moves `V` to the vector of `U'`, then `g' * g⁻¹` carries the vector of
`U` to that of `U'`. By the previous step it fixes the vector of `U`, so the two
vectors are equal, and `vec_injective` gives `U = U'`.

`atTorus_unique_source`: if `g` moves `V` and `g'` moves `V'` to the vector of
the same toral point `U`, then `g'` sends the base changes of `V` and `V'` to the
same vector. `adjoint_injective` and the injectivity of base change on rational
Lie vectors (`Lie.lieKernelMapLinear_base_injective`) give `V = V'`.

## Proof of the statement

Unfold the two identifications into conjugators `g, h` for `e` and `g', h'` for
`e'`. The point `T.lieMap X` is regular by `LeviTriple.toralRegular_lieMap_iff`
(module `Langlands.Endoscopy.Nonstandard.TripleAssemblyProof`). For a direction
`V` of the centralizer of `Y`, the identification `e` gives a toral point `U`
with `AtTorus A g V U` and `AtTorus B h (e V) (T.lieMap U)`, and `e'` gives `U'`
in the same way with `g'` and `h'`. `atTorus_unique` on the side of `A` gives
`U = U'`. Then `atTorus_unique_source` on the side of `B`, at the regular point
`T.lieMap X`, gives `e V = e' V`. So `e = e'`.
