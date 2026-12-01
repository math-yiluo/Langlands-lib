# One dimension bound for fixed vectors on all fibers of a unitary orbit

Module `Langlands.Representation.Plancherel.ProductInducedOrbitFixedDimension`,
namespace `Langlands.Plancherel`.

Let `π` be an irreducible admissible representation of the Levi `M`, and let `A`
run over the representatives of its unitary unramified twist orbit
(`UnitaryOrbitRepresentative`). The fiber at `A` is the normalized product
induction `I_{P×P}^{G×G}(A ⊠ Ǎ)` (`productInducedCoefficientObject`). The module
shows that its `H × H`-fixed vectors have dimension at most that of one space
independent of `A`, for every compact open `H ≤ K`.

## Definitions

- `unitaryOrbitFiberCompactEquiv A` is an equivalence between the restriction of
  the fiber at `A` to `K × K` and the fixed compact picture
  `productInducedCompactRepresentation h K π.obj`. It is the composite of two
  published equivalences. The first, `productInducedCoefficientTransport`, is the
  inverse transport along `unitaryOrbitRepresentativeEquiv`, which goes from the
  chosen parameter representative to `A`. The second, `productInducedCompactEquiv`,
  identifies the fiber of a literal unramified twist of `π` with the compact
  picture of `π`.
- `compactProductFixedSubgroup K H` is the subgroup `H × H` seen inside the group
  `K × K`.

## Result

`finrank_fixedVectors_fiber_le` assumes that the `H × H`-fixed vectors of the
fiber at `A` are finite-dimensional. Then the fixed vectors of
`compactProductFixedSubgroup K H` in the compact picture are finite-dimensional,
and they bound the dimension of the fiber's fixed vectors. The proof applies the
injective maps `fixedVectorsRestrictInvMap` and `fixedVectorsRestrictMap` to
`unitaryOrbitFiberCompactEquiv A`. The right-hand side does not depend on `A`.

## Provenance

Internal. This is the uniformity behind the compact picture of induced
representations used throughout Waldspurger (2003), VI.1–VI.3. All the induced
representations `I_P^G(π ⊗ χ)` with `χ` unramified have the same restriction to
the compact subgroup `K`.
