# Detecting nonzero genuine Levi modules on regular powers

`KPCoveredLeviStarDetectionStatement` asks for a nonzero local character value
of every nonzero finite-length genuine smooth representation `V` of a covered
standard Levi. It makes no irreducibility or square-integrability assumption
on `V`. This module gives the statement only.

## Data and normalization

Take a characteristic-zero nonarchimedean local field `F` containing a primitive
`n`-th root of unity for `n > 0`. In every rank use `steinbergKPCocycle` with
parameter zero, central Steinberg kernel and a coefficient map taking each
Steinberg defect to the inverse of `H`, where `H` is the Hilbert pairing or
its inverse. Twist by `determinantTwist H c` for an integer `c`. Use the given
local splittings and a single faithful coefficient character `ε`.

For a nonempty block shape `B` of `r` and `x` in its linear Levi,
`kpLeviStar` has projection the embedded tuple of powers `x i ^ n` and first
coordinate the product of the first coordinates of the corrected star lifts
`kpTwistedStarMap` in the blocks. These are the cochain-one coordinates of
`kpHilbertFamilyBlockMapData`. The determinants of the projections are powers,
so the cross terms between the blocks are trivial. The coordinate definition
also makes sense for a family of arbitrary cocycles and makes no compatibility
assertion for such a family.

`HasKPLeviStarValue` asks for admissibility and `JacquetLanglands.HasCharacterValue`
at this element. Thus for every Borel Haar measure the trace distribution
agrees locally with that measure times the given complex number. The assertion
requires some `x` with **each** block power regular semisimple and a nonzero
such number. There is no separation condition between different blocks.

## Origin

J. Zou, *Local metaplectic correspondence and applications*, §3.1, pp. 9–11,
(3.2) and Lemma 3.5, and §3.3, pp. 14–16, Lemma 3.11 and (3.8)
(`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
The test set here is larger than the separated elliptic set used in (3.8).
The intended argument uses that powers contain a neighborhood of the identity
in the linear Levi. At a fixed projection any two lifts differ by a coefficient,
which acts by a nonzero scalar. Vanishing on the indicated lifts would thus give
vanishing on the regular part of an identity neighborhood. Local integrability
of the character and full measure of the regular locus would force a small
compact open averaging projector to have trace zero, contrary to smoothness
and nonvanishing. This argument concerns an actual module, without a claim
of linear independence for virtual combinations.
