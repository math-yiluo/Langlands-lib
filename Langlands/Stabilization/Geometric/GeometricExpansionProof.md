# Proof of the geometric expansion and comparison criteria

`geometricExpansion` proves `GeometricExpansionStatement`. The argument
combines the transfer and inversion calculation of `coefficientRecursion`
with `properExpansion` and `localization`. These express the smaller stable
inputs, transfer laws and test variation used in Arthur, *A stable trace
formula I. General expansions*, §7, Lemma 7.2.

On each semisimple part lift the invariant coordinates through the invariant
basis. The endoscopic block is that lift in the quasi-split case and the
proper sum otherwise. The residual block is the lift minus the proper sum.
Quasi-split inversion gives the invariant coordinates of the endoscopic
block. The residual coordinates are those of the difference in the extended
endoscopic basis.

Local finiteness passes to a difference by taking the union of the two
sets of contributing parts. Apply `localization` to the blocks. The resulting
finite support on each test allows subtraction and addition under the sum
and gives linearity. Expanding in the respective bases gives the three
finite-support sums. Their indicators for the prescribed covering sets
leave every term unchanged. On matching tests `properExpansion` gives
the sum over auxiliary groups. In the quasi-split case addition of the
residual restores the invariant form.

For the forward direction, an admissible test misses any part outside
the elliptic range. Indeed, a point in the intersection would identify
the Weyl tuple on the whole part with a tuple on the support of the test.
There are no excluded parts in the orbital range. The desired equalities
now follow term by term. On stably null tests the stable basis elements
vanish by definition, and the other coefficients vanish by hypothesis.

Conversely, use `localization` with local variation to detect the
difference of the endoscopic and invariant blocks. On each allowed part
it vanishes, so its invariant coordinates vanish. For stability apply the
corresponding detection result with the stable span hypothesis to the
residual blocks. Finally `coefficientRecursion` supplies the elliptic
support inclusions, and the admissibility equivalences in `localization`
identify the allowed indices. Within `ΔEell`, exclusion from `Δell` is
exactly exclusion from the stable basis.
