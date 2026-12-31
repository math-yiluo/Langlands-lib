# Discrete descent on averaged double cosets

This module connects the finite expansion test of `SourceCosetPacket`
with the recursive comparison in `SourceDiscreteComparison`. The
application is to the character expansions in Arthur, *A stable trace
formula III. Proof of the main theorems*, §5, Lemma 5.1, pp. 65–71.

`SourceFactor.generator` averages an ordinary double coset test using
`normalizedSourceAverage`. Two linear maps out of the compact tests
which agree on these generators agree everywhere. Indeed their pullbacks
along averaging agree by `sourceCoset_ext`. Evaluation on the chosen
representative of each compact test and
`normalizedSourceAverage_representative` give the result.

Fix a source factor and one of its labels. `CosetDescent` concerns a
class of linear maps from the compact tests into adelic tests, indexed by
the site, the grouping of spectral parameters and the radius. It requires
finite profiles, a common set of places for the generator images, and
linear lifts of active transfers back in the class, with equality modulo
the transfer kernel on generators. For the characters in the grouped
slice, the pullbacks of `Site.supportForm` to ordinary local tests must
satisfy `CosetPacket` with a common bound on the selected twist orbits at
each map. The finite lists and the coefficients can vary with the
character.

`CosetDescent.source` takes `NullThrough` at the starting rank. It
restricts the class to ranks at most this rank and nonnegative radii.
Proper descent decreases the rank and adds a nonnegative shift, so the
lower kernel condition follows throughout this class. By `cosetPacket_iff`
and the section identity the character is the full row of a distribution
with the required twist expansion. Transfer vanishing for generators
extends by linearity, so the common places still work and each transfer
active on a compact test is active on a generator. The same extensionality
argument gives the lift identity for every test.

`CosetDescent.factor` restricts a map at the starting site and a
nonnegative radius to the allowed tests of the factor. This gives
`FactorDescent` for such a variation, conditional on the class and its
properties above and the lower kernel identities from induction.
