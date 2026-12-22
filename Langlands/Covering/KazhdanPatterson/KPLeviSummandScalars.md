# Simultaneous block scalars of an adelic Levi summand

`HasBlockScalars` tests all the lower-rank covers acting through their full
adelic block inclusions at one tame finite place. In each block the test is
`HasScalarTwistedPower`, so only elements with determinant in the power
subgroup enter the scalar identity. `HasBlockScalars.localize` uses
`fullBlockEquiv_twistedEmbedding` to identify these actions with the
corresponding local block actions for any choice of Levi cocycle comparison.
Consequently the simultaneous tests imply `HasScalarPowerBlocks`.

`eventually_blockScalars_of_factors` concerns an irreducible isometric
representation of the adelic covered Levi on a nonzero complex Hilbert
space. Assume Mezo's first condition and that the full blocks of rank
at least two act as genuine factors. The first condition gives the
coprimality needed for `eventually_scalarTwistedPower` on each of these
blocks. For a block of rank one, `powerBlockCommute_self` and
`powerBlockFactor` imply that its power subgroup acts centrally. The
unitary Schur lemma therefore gives a scalar operator on the whole space.
The one-place inclusion preserves determinant powers, so this argument
works at every tame place for rank one. Intersecting the finitely many
cofinite sets yields simultaneous tests at almost all tame finite places.
