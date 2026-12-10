# Haar measures on twisted slice centralizers

In the setting of `TwistedSliceCentralizer`: `δ ∈ GL_n(E)` with semisimple twisted adjoint and
fixed algebra `S`.

## Main declarations

- `subgroupMapContinuousMulEquiv`: a subgroup and its image under a topological group embedding
  are isomorphic topological groups.
- `isClosed_adjointFixedAlgebra`: the fixed algebra of a twisted adjoint is closed in `M_n(E)`.
- `isClosedEmbedding_fixedUnits`: the inclusion `Sˣ → GL_n(E)` is a closed embedding.
- `exists_twistedSliceCentralizerMeasure` (**Haar measures on slice centralizers**): there is an
  open neighbourhood `V` of `0` in `S` such that for every `u ∈ Sˣ` with `u - 1 ∈ V`, every right
  invariant Haar measure on the centralizer of `u - 1` in `Sˣ` pushes forward to a right invariant
  Haar measure on the twisted centralizer of `u δ` with the same image in `GL_n(E)`.

## Proofs

`S` is the set where the continuous map `α` agrees with the identity, hence closed, and the units
of a closed subalgebra embed as a closed subgroup (`isClosedEmbedding_unitsMap`). On the neighbourhood of
`exists_twistedSliceCentralizer` the twisted centralizer of `u δ` is the image of the centralizer
of `u - 1` under this closed embedding, so `subgroupMapContinuousMulEquiv` identifies them as
topological groups, and the image of a right invariant Haar measure under an isomorphism of
topological groups is a right invariant Haar measure.

## Origin

Elementary topological group theory, used to transport centralizer measures in semisimple descent.
