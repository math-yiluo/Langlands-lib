# Coherence of simple character sets

`simpleCharacterCoherence` proves `SimpleCharacterCoherenceStatement` for
two simple strata with the same hereditary order, level `n`, and depth `m`,
for a fixed additive character of the specified conductor and any choices
of defining sequence. The field and vector space have independent universes.
An equality of the domains `H^{m+1}` transports the first character set to
the domain of the second. A character in their intersection implies
equality of the sets.

The reduction `simpleCharacterCoherenceFromRatios` first sets the initial
stratum depths to zero while preserving the tails of the defining sequences.
At `m ≥ ⌊n/2⌋` the trace formula makes each character set subsingleton, so
the common character gives equality. Below that cutoff, the group formulas
identify the two domains at the adjacent depth. Descending induction and
surjectivity from `simpleCharacterRestrictionTheorem` give equal
restriction images.

Each approximation step retained in a core has critical depth `r` with
`⌊r/2⌋ ≤ m`. Each core stops with `m` strictly below its half-cutoff. Thus
`k = 2m + 1` is at least the stratum depth of either core approximation and
strictly below both core critical depths. Intersecting with the unit
filtration of the common hereditary order at `k + 1` identifies the two
domains at depth `k`. The trace twists are trivial on this common domain,
so the shared character restricts to a character of both cores there.
The intertwining formula places both core centralizers in the
self-intertwining set of this restriction. Since `⌊k/2⌋ = m`, covariance
at depth `m` with parameter `k` gives the same trace factor for every
character on a given core. Cancelling the factor shows that the
self-intertwining set of the restriction intertwines the quotients of core
characters at depth `m`. The twist from a core to the original stratum also
cancels in each quotient.

Both core centralizers therefore intertwine `χ / θ` for every character `χ`
on either side, where `θ` is the shared character. If `χ` and `φ` have the
same restriction, their quotient `η = χ / φ` is trivial on the adjacent
subgroup and inherits this intertwining. Over each core parameter field, the
positive filtered-unit determinant theorem at `m + 1` gives factorization of
`η` through the relative determinant on the filtered units.
`factorsThroughCentralizerDet_of_intertwined_simpleHGroup` applies
`intertwinedUnitCharacter` after pulling the character back to the unit
filtration over that field. Multiplication by `η` preserves each core
character set and hence each original character set. In particular,
`θ * η` belongs to both sets. Ternary closure puts
`(θ * η) / θ * φ = χ` in the set containing `φ`, which gives both inclusions.

Bushnell and Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), (3.5.8), printed pp. 120–121 (PDF pp. 132–133), uses restriction,
core approximations and determinant factorization. The common restriction
depth here uses the covariance calculation of (3.3.9), printed p. 108
(PDF p. 120). The determinant criterion is the algebraic form of (2.4.11),
printed pp. 72–73 and 78 (PDF pp. 84–85 and 90). Source
`bushnell-kutzko-1993-admissible-dual-gln`, retained PDF SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
