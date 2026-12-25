# Transporting the central splitting

`starCentralPresentation` proves `StarCentralPresentationStatement` of the
module `Langlands.Endoscopy.CoTempered.StarCentralPresentation`, with the
same hypotheses and universe parameters. It constructs the structure
`StarCentralModel` of `Langlands.Endoscopy.CoTempered.StarCentralField` at
the given central key `z` and at the residual key of the given presentation
`q` of `z`.

## Compatibility at the central key

The private lemma `central_compatible` shows that the operators `L.ops K`
satisfy `Compatible` at `z`. The packet input `L.PacketInput G`, the form of
Hypothesis 1.10.4 of AGIKMS given by `LocalSystem.PacketInput`, has two
clauses. If `z.G = G`, the first clause applies because `z.ψ` is tempered.
If `z.G.degree < G.degree`, the second clause applies to every parameter.
Either clause gives `LocalSystem.Relations` at `z`. Its second component is
the local intertwining relation `ALIR`, whose first component is
`Compatible`.

Applied to `q`, compatibility gives counts `N : q.Counts`, an
`InductionData` from the residual packet to the packet at `z`, and a
splitting `Z`. For each class `c` in the support of the residual packet,
`Z c` realizes the induction `(L.ops K).ind q c` as the direct sum, in the
sense of `Summands`, of the models of the labels `N.label c.val s`. The
sign clause of `Realizes` is not used.

## The fields of the model

The key `z` and the conditions on family, temperedness, parity sign and
target group are hypotheses of the statement. They fill the fields `z`,
`same`, `temp`, `sign` and `group`. For `block`, take the GL factor
`q.gl j`. The block identity `q.blocks` writes the blocks of the parameter
at `z` as the sum of the residual blocks, the multiset of the factors
`q.gl i` and the multiset of their conjugate duals. So `q.gl j` lies in the
blocks at `z`, and the character hypothesis is the required trace identity.

## The splitting

Fix a standard induction model `I` of the central segment of length one
from the residual group to the group at `z`. Let `c` be the support class of
the residual occurrence `d`. The last hypothesis gives an equivalence `e`
from `(L.ops K).ind q c` to the induction by `I` of the label of `d`. The
private lemma `transport_split` carries `Z c` along `e`: it composes each
inclusion with `e` and precomposes each projection with the inverse of
`e`. The inverse identities of `e` give the retraction and orthogonality
laws. Since `e` is linear it commutes with the finite sum, so the
projections followed by the inclusions still sum to the identity.

The index type is `N.Summand c.val`, which lies in universe `o` as
`StarCentralModel` requires. Each summand `s` goes to the occurrence
`N.matchOcc ⟨d, s⟩` of the packet at `z`. By `N.preserves` the label of
this occurrence is `N.label c.val s`. Rewriting the family of summand
models along this identity turns the transported splitting into the
required one. The argument uses the single occurrence `d` and the
bijection `matchOcc`, so it needs no multiplicity one and allows repeated
labels.
