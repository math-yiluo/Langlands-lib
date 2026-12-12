# Character proportionality for a metaplectic tensor product

`KPTensorStarTraceStatement` gives the character comparison used in the proof
of Proposition 3.4 of J. Zou, *Local metaplectic correspondence and applications*,
pp. 10–11, through Corollary 2.4 on pp. 8–9 and the block stars in Lemma 3.5
(`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
This module states the proportionality and leaves its proof and the numerical
value of the constant outside its scope.

Take a characteristic-zero nonarchimedean local field containing a primitive
`n`-th root of unity, `n > 0`. In every rank use the parameter-zero Steinberg
cocycle with central kernel and coefficient map taking the defects to the
inverse of `H`, where `H` is the Hilbert pairing or its inverse. Twist by
`determinantTwist H c` for an integer `c` and fix local splitting data and a
common faithful coefficient character. For any nonempty block shape, let `V`
be a genuine metaplectic tensor product of irreducible genuine smooth block
representations `σ i`, with any ambient central character and comparison map
as in `IsGenuineMetaplecticTensorProduct`.

There is a single nonzero complex number `u` with the following property.
For any tuple `x` whose block powers `x i ^ n` are regular semisimple, suppose
`HasKPBlockStarValue` holds with values `b i`. This means that each block
representation is admissible and has the indicated local distribution character
value at the corrected star lift of `x i`. Then `V` is admissible and has
character value `u * ∏ i, b i` at `kpLeviStar` of `x`, in the sense of
`HasKPLeviStarValue`. No regularity across different blocks is required.

The reason for the proportionality is that on the open determinant-power
subgroup the restriction of the tensor product and the tensor of the
restrictions have the same constituents with proportional multiplicities.
The common constituent in the tensor predicate and conjugation by the full
Levi give the common orbit. The trace on the product factors on tensor tests.
Each star projects into the determinant-power subgroup, where
`comparisonCochain_eq_on_blockPower` identifies the supplied map with the
cochain-one comparison. Thus the product of stars in this comparison is
exactly the point used to evaluate the Levi character. The argument for this
step does not need a linear lift of any block representation.
