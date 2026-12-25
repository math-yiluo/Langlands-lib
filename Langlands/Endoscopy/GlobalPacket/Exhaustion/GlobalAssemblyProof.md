# Proof of assembly over linear parameters

`globalAssembly` proves `GlobalAssemblyStatement`. That statement is an
implication whose hypotheses include `PacketComparisonStatement`, the
statements on which it is itself conditional, `HeckeExhaustionStatement`
and `HeckeMultiplicityStatement`. The proof applies these hypotheses and
uses no proof of any of them.

The proof first takes the Hecke partition from the hypothesis
`HeckePartitionStatement` and uses class injectivity and exclusion off the
parameter image in the hypothesis `HeckeExhaustionStatement`. The resulting
decomposition gives pairwise orthogonality and a convergent series of
projections in the full discrete space. At each parameter, the hypothesis
`PacketComparisonStatement`, applied to the matching data of that parameter,
gives the sum of selected occurrence traces and an isometric equivalence on
the corresponding summand. The other trace sum follows from the hypothesis
`HeckeMultiplicityStatement` and trace class from the counted discrete
spectrum.

The auxiliary lemma `assemble` embeds each external space into the discrete
space by the inverse fibre isometry followed by inclusion. Its range is the
whole corresponding internal summand. Orthogonality transfers to these
embeddings. Each projection in the convergent series belongs to one range,
so the closed span of the ranges contains every discrete vector. This gives
an `IsHilbertSum` and its linear isometric equivalence. The formula for the
inverse on single coordinates gives the asserted range equality.

For an ambient bounded operator preserving every summand, apply the operator
to the convergent series of embedded coordinates. Closedness shows that the
image lies in the discrete space. On a single coordinate the compression
acts by the conjugate of the summand compression. Applying a continuous
coordinate evaluation after the discrete compression to the original
series leaves just one nonzero possible term. This gives the coordinate
formula on all vectors. Finally `canonicalIntegratedAction_mem_of_invariant`
turns the group invariance of each summand into invariance for an integrated
symmetric test. The individual intertwining identities then give the stated
actions on occurrences.
