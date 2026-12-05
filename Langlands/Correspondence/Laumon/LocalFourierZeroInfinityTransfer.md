# The local Fourier transform at `(0,∞')` as generic monodromy of the global transform

## Statement

Let `k` be a finite field, `ℓ` a prime different from its characteristic, `ψ ≠ 1` an
additive character of `k`, and `K` a bounded constructible complex on the affine line.
The main theorem
`localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative` takes:

- the hypothesis `LocalFourierChartComparisonStatement` (Laumon's Lemme (2.4.2.1));
- a lisse sheaf `V` on the punctured trait at `0` with a representative
  `e : LocalFourierRepresentative ℓ K V .zeroInfinity`, an isomorphism from the
  restriction of `K` to the trait at `0` to `j_!V[1]`;
- `hU`: the cohomology sheaves of `K` are lisse on `𝔾_m`;
- `hz`: the degree `-1` stalk at `(∞, ∞')` of the global vanishing cycles
  `localFourierGlobalVanishingCycles ℓ ψ .infinityInfinity K` is zero.

It concludes that the degree-one nearby stalk defining `F^(0,∞')(V)`, with its action
`localFourierNearbyStalkAction ℓ ψ .zeroInfinity (localFourierInput ℓ V)`, is
equivariantly isomorphic (`IsEquivariantlyIsomorphic`) to
`infiniteFourierTargetNearbyStalkAction ℓ ψ K`. The theorem is a reduction: it proves
the equivariant identification from `LocalFourierChartComparisonStatement` and does not
prove that statement.

## Contents

- `infiniteFourierTargetNearbyStalkAction ℓ ψ K σ`: the action of `σ` on the degree
  `-1` stalk at the closed point of the nearby cycles
  `infiniteFourierTargetNearbyCycles ℓ ψ K` on the identity chart of the trait at `∞'`.
  These are the nearby cycles of `infiniteFourierTargetComplex ℓ ψ K`, the pullback to
  that trait of the compactified transform of `K`. The action is induced by the
  canonical action `nearbyCyclesAction`. It is the generic monodromy at `∞'` of the
  transform of `K`.
- `localFourierZeroInfinityNearby_isEquivariantlyIsomorphic_of_representative`: the
  main theorem stated above.

## Proof

The proof composes two equivariant isomorphisms.

1. `LocalFourierChartComparisonStatement` at the phase `(0,∞')` gives a global system
   `S`, a local system `T`, and, for `K` and the representative `e`, an invertible chart
   comparison that is equivariant for `S` and `T`.
   `localFourierNearbyStalkAction_isEquivariantlyIsomorphic_global` (module
   `LocalFourierInfinityZeroTransfer`) turns it into an equivariant isomorphism from the
   nearby stalk defining `F^(0,∞')(V)` to the degree `-1` stalk of the global vanishing
   cycles at `(0, ∞')`, with the action `localFourierGlobalStalkAction ℓ ψ .zeroInfinity
   S K`.
2. The stationary phase at `∞'` is proved in the Library (`fourierInfinityStationaryPhase`).
   It gives a system `S₀` on the chart at `∞'` with `S₀.IsSystem` and
   `IsInfiniteFourierStationaryPhase ℓ ψ S₀ K`. By `hU`, its stationary-phase fan over
   the singular points of `𝔾_m` is a limit. Every such point is the image of `(0, ∞')`
   or of `(∞, ∞')` (`infiniteFourierGmSingularPoints`), and by `hz` the degree `-1`
   stalk at `(∞, ∞')` vanishes. So the restriction from the target nearby stalk to the
   stalk at `(0, ∞')` is an isomorphism in degree `-1`
   (`isIso_homology_infiniteFourierStalkRestriction_zeroInfinity`). The systems `S₀` and
   `S` act in the same way on the stalk at `(0, ∞')`
   (`localFourierGlobalStalkAction_zeroInfinity_eq`, whose invertibility hypothesis on
   the vanishing triangle is the first clause of the stationary phase). Hence
   `zeroInfinityStalkRestrictionIso_comm` makes that isomorphism intertwine
   `infiniteFourierTargetNearbyStalkAction ℓ ψ K` with the action of `S`.

The first isomorphism composed with the inverse of the second is the conclusion. The
proof raises the heartbeat limit to `800000`.

## Source

Laumon (1987), Proposition (2.5.3.1), printed p. 165, computes the local Fourier
transforms of the trivial and Kummer characters. Its proof, printed p. 166, reads
`F^(0,∞')` off the restriction to the punctured trait at `∞'` of the global Fourier
transforms of `j_!` of the constant sheaf and of a Kummer sheaf on `𝔾_m`, through
(2.3.2.1), (2.3.3.1) and (2.4.2.1). The stationary phase is Proposition (2.3.3.1)(iii),
printed p. 161, and the identification of the term at `(0, ∞')` with `F^(0,∞')` is
Lemme (2.4.2.1)(i), printed p. 162. This module carries out that identification with the
arithmetic actions for any `K` with the stated properties. The vanishing at `(∞, ∞')`
is a hypothesis here; for `j_!F[1]` with `F` tame at `∞` it comes from Lemme
(2.4.2.1)(iii) and (2.5.3), printed pp. 162 and 165.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
