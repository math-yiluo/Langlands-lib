# The lower fibre trace in the prescribed local coordinates

`CyclicInductionFibreLowerTraceTransportStatement` starts with an admissible
finite local component of a cuspidal presentation at a place `p` of a number
field `K`. Let `F` be a nonarchimedean local field and `φ` a bicontinuous field
isomorphism from the completion at `p` to `F`. The continuous group equivalence
`e` carries the group in the completion to `GL(N, F)` by applying `φ`, relabelling
the indices along the rank equality, and conjugating by a given `x` in `GL(N, F)`.

For a unit character `κ` of `F` and a nonzero `κ ∘ φ` intertwiner `A` at the
completion, the statement supplies a nonzero `κ` intertwiner `B` on the reindexed
component over `F`. The twisted character with `B` on a test `f` and the
pushforward of a Haar measure along `e` is the twisted character with `A` on
the pullback of `f` and the original measure. The reindexed component is
defined using the field isomorphism and the rank equality.

The statement is a change of coordinates for the local trace used by Henniart
and Herb, *Automorphic Induction for GL(n) (over Local Non-Archimedean Fields)*,
§§3.7–3.9 and 8.9–8.10. It combines `fibreTwistedDistributionTransport` with
`cyclicInductionFibreTwistedConjugation`. The proof checks that relabelling
preserves the determinant and that the coefficient map transports the unit
character. It then applies the two trace equalities in succession. Functoriality
of measure pushforward and composition of test pullbacks identify their
composite with transport along `e`.
