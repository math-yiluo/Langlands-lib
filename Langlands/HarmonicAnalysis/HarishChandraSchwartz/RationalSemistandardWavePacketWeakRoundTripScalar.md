# The target scalar against the dual round trip on a representative

This module specializes the scalar identity of
`DynamicCommonLeviPairRoundTripValue` to the data of an orbit point in the
semistandard wave-packet setting. Its result is the scalar part of the
comparison after equation (10) of Waldspurger, *La formule de Plancherel pour
les groupes p-adiques*, VI.4.1(ii), printed p. 313. There the round-trip
scalar `j(ω)` of the two opposite intertwining operators is compared with
the canonical scalar whose reciprocal enters the Plancherel density
`µ(ω)`.

## Special compacts split along common-Levi parabolics

`commonDecomposition_projection_mem_of_specialCompact`: let `S → G` be a
maximal split torus with generic cocharacter `ν`, and let `K` have the
special-vertex properties of `SpecialCompactProperties` for `(S, ν)`. Let
`ξ` be a cocharacter of `S` whose composite with the torus has the same
centralizer as a cocharacter `χ` of `G`. Then the projection of `P(ξ)` onto
the literal Levi of `χ` (`commonDecomposition`) maps `P(ξ) ∩ K` into `K`. By
`semidirect_compact_split_iff`, it suffices that `m u ∈ K` with `m` in the
Levi and `u` in the radical implies `m ∈ K`. This is
`mul_mem_iff_of_weylRepresentatives` for the special compact.

## The identity on an actual representative

`targetScalar_unitaryValue_mul_roundTrip` fixes the comparison data `C`, a
component index `t`, an index `q` with a compact Weyl lift `n`, and a
representative `A` of a point in the orbit of that component. Let `B` be the inducing object of `A` conjugated
by the point `g` of `n`, a representation of the literal Levi of the
conjugated cocharacter `χg`. The theorem also takes a special compact `L`
equal to all the compacts in the data (`SourceCompactCompatibility`) and
Iwasawa decompositions of the comparison compact for the target parabolic
and its opposite. Let `Ps` be opposite scalar data for the target
cocharacter on `B` changed to it, with reciprocal canonical scalar regular
on the unitary characters. Let `p₁` and `p₂` be continuations, on the smooth
contragredient of `B`, of the compact integrals from the opposite parabolic
of the comparison data to the target parabolic (`p₁`) and from the target
parabolic back to the opposite one (`p₂`), both regular at the trivial
character. Then there are a vector `u` of the target compact picture of the
contragredient and a functional `ℓ` with `ℓ u = 1` such that the value at the
trivial character of the reciprocal canonical scalar times the coefficient
`ℓ (p₁(1) (p₂(1) u))` of the round trip from the target parabolic to its
opposite and back is `1`. In Lean this coefficient is
`p₂.continuedCompositeScalar p₁ u ℓ`, the coefficient of `p₁ ∘ p₂`.

The proof obtains the special-vertex properties of the comparison compact
from `SourceCompactCompatibility`. It derives the two Levi-projection
stabilities from the first section, takes the nonemptiness of the two
contragredient full domains from
`exists_regularizedWeakRepresentativeContinuations`, and applies
`DynamicCommonLeviPairRoundTripValue.unitaryValue_mul_roundTrip` with the
normalization data of the conjugated representative.

The module raises the heartbeat limit to 3200000 for its elaboration.
