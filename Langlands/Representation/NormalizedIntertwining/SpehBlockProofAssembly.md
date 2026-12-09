# The centered Speh reversal embedding

The internal reversal in the square-integrable segment diagram of Mœglin and
Waldspurger uses the image of the induced local reversals. The source of that
image can be written as induction of the Speh blocks by choosing each local
image inclusion. The resulting map induces the inclusions at the segment
centers and then applies inverse induction in stages.

The evaluation proof regroups the fine tensor along the segment positions.
Inverse induction in stages evaluates each inner factor at the identity of
its block. The evaluation formula for induced block maps then gives the
tensor product of the evaluations of the local image inclusions.

Each local value factors as a surjection to its image followed by the image
inclusion. Induction of the surjections stays surjective. Thus the product of
local reversals has the same range as the map obtained by inducing the image
inclusions and reversing the induction in stages.
`normalizedHolomorphicAt_of_centeredSegmentReversalFactorization` uses this
range equality and the evaluation formula in the descent to the coarse
operator. It takes as a hypothesis that every value of the restricted normalized
presentation of the segment reversal at the given parameter is the product in
stages of the local reversals.

`spehBlockHolomorphy_of_squareIntegrableSegmentDiagram` derives the theorem
for Speh blocks from the Langlands quotient image statement and the
square-integrable segment diagram statement. By the centered reduction it
suffices to treat blocks attached to centered segments. For each segment the
Langlands quotient image statement gives a local normalized presentation that
is regular at the segment center, with value having image isomorphic to the
given Speh block. The local values form the local reversals.

The factorization hypothesis is then proved as follows. The product of the
local reversals in stages factors through one fixed linear map of compact
charts, independent of the parameter. Wherever the ambient normalized
presentation of the reversal is regular along the line of segment parameters,
its value equals the product in stages, by the continuation of the normalized
segment reversal. A value of a restricted presentation is therefore the
product in stages: a family that agrees with the ambient values where these
are regular and is induced by a fixed chart map is determined by this
agreement.

Source: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l’École normale supérieure 22 (1989), §I.8, p. 634.
