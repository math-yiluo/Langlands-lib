# Restriction of character identities and packet hypotheses

The theorem `starBoundedInputs` proves `StarBoundedInputsStatement` of
[the statement page](StarBoundedInputs.md), with the same universe
parameters. Its degree ranges are those of AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Hypotheses 1.10.4 and 5.1.1. The proof uses the
occurrence equivalence `StarBounded.occ`, the residual bound
`StarBounded.residual_le` and the restriction of induction data
`StarBounded.restrictCounts` and `StarBounded.restrictRealizes` of
[`StarBoundedProof`](StarBoundedProof.md), together with the degree
identity of `Classification.localFactors`
([`LocalFactorsProof`](../Classification/LocalFactorsProof.md)).

## Distributions

Let `x` be a key with `x.G.degree ≤ N`. The occurrences of
`StarBounded.table B N` at `x` are the occurrences of `B` carrying this
bound, and `StarBounded.occ` is the projection, an equivalence. The
normalized packet sum is reindexed along it. The index normalization, the
test, and the label and pairing of each occurrence are unchanged. This
gives equality of the distributions at every component `s`
(`StarBounded.distribution`). The connected value is the distribution at
the zero component. Hence the connected values agree as well, also after
transport along an equality between the parameter of `x` and another
parameter, which is eliminated first (`StarBounded.connected`).

## Endoscopic values

The restricted transfer data `StarBounded.transfer N D` keep every factor
key, factor parameter, embedding and matching relation of `D`. By
`localFactors`, the standard degrees of the two ordered factor keys chosen
at `x` and `s` add up to `x.G.degree`. Each of them is therefore at most
`N`. The connected values on the two factors then agree separately by
`StarBounded.connected`, and so does their product, the value of the
endoscopic data (`StarBounded.endoscopic`).

## Character relations

Let `G` be an index with `G.degree ≤ N` and `ψ` a parameter of `G`
(`StarBounded.character`). The restricted table has the same parameter
and block data, so `Presents` holds unchanged. The sign condition of `Paired` is
needed only on the bounded occurrences, where it is the original
condition. ECR1 for the restricted packet follows from ECR1 for `L`
because the connected values agree, with the same matching hypothesis.
ECR2 follows from the equality of the distributions and of the endoscopic
values, again with unchanged support and matching hypotheses.

## Intertwining identity

Let `p` be a presentation of `x` for the restricted table. Its residual
key has degree at most `N` by `StarBounded.residual_le`. The normalized
sum of twisted operator traces over the residual occurrences is therefore
reindexed by `StarBounded.occ` at the residual key. The operators of
`StarBounded.operators` at an inducing class are those of `R` at the
underlying class, so the sum equals the sum for `R` at the transported
presentation `StarBounded.presentation B N x p` and the transported word
`StarBounded.word p z` (`StarBounded.value`).

In `StarBounded.alir`, a realization of the transported presentation for
`R` is restricted by `StarBounded.restrictCounts` and
`StarBounded.restrictRealizes`. This gives the compatibility clause of
`ALIR`. For the identity clause at a word, the original identity is
combined with the equality of distributions and with `StarBounded.value`.
For its endoscopic clause, it is combined with `StarBounded.endoscopic`
and `StarBounded.value`.

## Tempered subset

The support of a packet is the range of its labels. A label of the
restricted packet is the label of the underlying occurrence of `B`, so the
restricted support lies in the support of `B`, and temperedness of the
supported classes descends (`StarBounded.tempered`). The map from
occurrences to the support is injective for the restricted packet because
it is injective for `B` and the projection is injective. It is surjective
because every element of the support has a witnessing occurrence. The
character labeling is the restriction of the labeling for `B`, obtained by
projecting the witness of each supported class. This part does not use the
degree bound.

## The two implications

Assume `G.degree ≤ N`. For `PacketInput`, the tempered clause at `G` is
transported by `StarBounded.relations` with this bound. In the clause for
indices `H` with `H.degree < G.degree`, the bound `H.degree ≤ N` follows.
For `TemperedInput`, an index `H` with `H.degree ≤ G.degree` again has
`H.degree ≤ N`. The character relations then transfer by
`StarBounded.character` and the tempered subset condition by
`StarBounded.tempered`.
