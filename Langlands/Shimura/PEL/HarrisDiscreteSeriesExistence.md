# Existence of a Harris discrete-series packet member

`harrisDiscreteSeriesExistence` proves `HarrisDiscreteSeriesExistenceStatement`
for the real Harris similitude group. For every irreducible coefficient
representation with central character \(\chi\) and every Haar measure on the
norm-one group, it gives a Hilbert representation with square-integrable
compact-finite coefficients, central character \(\chi^{-1}\), and the
infinitesimal character of the dual coefficient. The norm-one action is
unitary. The carrier can be taken in any universe.

The source of the existence assertion is Harish-Chandra, *Discrete series
for semisimple Lie groups. II. Explicit determination of the characters*,
Acta Math. 116 (1966), Theorem 16, §41, printed pp. 96–100. The packet
conditions for the similitude group are those in Kottwitz, *On the
λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), printed p. 657. The proof here constructs the
member explicitly using the signature charts and the ball discrete series.

## Positive multipliers

`harrisDiscreteSeriesExistence_of_singlePlace` handles rank at least three
or more than one real place using the positive-multiplier construction.
At the distinguished place it takes the ball discrete series with weight
given by the negative reverse of the coefficient's highest weight. At each
compact place it takes a unitarized finite-dimensional highest-weight
representation of the dual coefficient weight. The tensor action is
transported to the norm-one group and extended using the inverse coefficient
character. The placewise enveloping-algebra characters give the required
dual infinitesimal character.

## Rank two with a single real place

The norm-one group has a multiplier-one subgroup of index two, with the
other coset represented by the exchange point. The proof induces the ball
representation from the multiplier-one subgroup. The two induced
coordinates restrict to the original action and its exchange conjugate.
`HarrisSignedInducedAction` gives irreducibility, unitarity, and square
integrability. `HarrisSignedInducedFinitePart` gives the compatible
compact-finite Lie action, strong differentiation, and admissibility.
The sum of the ball weight equals the sum of the dual coefficient weight,
so `HarrisSignedInducedCentre` gives the inverse coefficient character
on the norm-one centre.

The proof applies `signedNormOneExtension` to extend the induced action
to the full group. The resulting finite part has an infinitesimal
character by `harrisFinitePartInfinitesimalCharacter`. At the only real
place, the reversed matrix enveloping centre maps into the full
enveloping centre. Its scalar action transfers first to the norm-one Lie
action and then, through the surjective first-coordinate projection, to
the ball model in the reindexed tensor realization. The formula
`harrisCompactTensorLie_place_distinguished` computes this scalar.
`character_harrisBallRightWeight` identifies it with the transposed
character of the dual coefficient at that place. This gives the common
infinitesimal character on the norm-one Lie algebra.

`isPacketMember_signedNormOneExtension` now gives packet membership.
`RealRepresentation.exists_isPacketMember_ulift` transports this member
to the prescribed carrier universe.
