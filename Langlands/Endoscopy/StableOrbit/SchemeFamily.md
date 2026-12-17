# Normalized orbital families from scheme actions

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.5.1 and 1.7,
uses a single centralizer measure throughout a stable class. This module
implements that construction for a scheme action with a commutative
stabilizer. In the regular semisimple application the base point comes from
the Kostant section. Here the rational point `x` and the group scheme
isomorphism `j` from `J` to its stabilizer are inputs.

Let `G` and `J` be affine groups of finite type over a nonarchimedean local
field `k`. The scheme acted on is separated over `k`. Take a Galois extension
`L` with a Hausdorff topological ring structure inducing the given topology
on `k`. Write `B` for `G(L)` and `F` for its Galois-fixed group. The map
`sectionIsotropy` extends points of `J(k)` to `L` and uses `j` to place them
in the stabilizer in `B`.

Given a right-invariant Haar measure `dg` on `F` and a Haar measure `dt` on
`J(k)`, `sectionFamily` constructs quotient measures for all rational
classes in the orbit over `L`. The descent homeomorphism with `G(k)` gives
local compactness and second countability of `F`, hence regularity of `dg`.
Regularity of `dt` follows from the rational point Haar theorem. Closedness
of the stabilizer and commutativity on coefficient points allow
`normalizedFamily` to transport `dt` by conjugation and form the quotient
measures. The volume-one normalization of `G(𝒪)` in §1.7 is a choice of
`dg` in applications.

`sectionFamily_isNormalized` verifies the normalization for the specified
map `sectionIsotropy`. The key identity `coefficientStabilizerEquiv_extend`
identifies this map with the composite of `fixedStabilizerHomeomorph` and
the inclusion of the rational stabilizer into the coefficient stabilizer.
The result then follows from `normalizedFamily_isNormalized`.

For finitely many rational classes, `stableSectionIntegral` sums the
orbital integrals with weight one, the trivial character case of Definition
1.7.1. The integrand uses the inverse action on each representative.
`stableSectionIntegral_eq` assumes `OrbitalTransportStatement` and local
constancy of the Galois orbit maps on `B`. Commutativity gives the
centrality hypothesis for transport. Applying `orbitalIndependence` to the
transported families proves equality with the sum for any other family
normalized by these same data.
