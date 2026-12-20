# The Aubert comparison on pairs of packet summands

`CoTempered.AubertPairsStatement` isolates two steps in the use of Corollary B.3.3 in the proof of Lemma 6.3.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §6.3 and Appendix B, pp. 159–161. These are derived statements about passage between the operator comparison and the two-summand test.

## Compatibility with inclusions

Let $Q_i$ and $P_i$ be the two parts of the tempered and co-tempered inductions, respectively. In `AubertModel.Matched` the restrictions of these parts are objects of the category on which the linear Aubert functor $D$ acts. The given identification $\iota$ of the dual induction with the co-tempered induction fits into two squares. For each $i$ there is an isomorphism $\iota_i$ from the dual of the restricted $Q_i$ to the restricted $P_i$, with
$$
\iota\circ D(\mathrm{incl}_{Q_i})=\mathrm{incl}_{P_i}\circ\iota_i
$$
after restriction. The first assertion gives `AubertTransport` on the underlying spaces. The intended map sends an intertwiner $f$ to the underlying linear map of $\iota\circ D(f|_H)\circ\iota_i^{-1}$. The two identities in the transport express the square and its compatibility with postcomposition by the tempered operator.

## Tempered input for the reflection

For a one-block presentation and two distinct summand indices in the splitting of one induction, `AubertPair` requires an internal decomposition with precisely those ranges. It also specifies a swap to a tempered parameter, an identification of the point groups, a one-block presentation there and a residual occurrence. `TemperedPair` uses a splitting with the restriction of the pairing, the full scalar relation on that induction, sign-valued and injective ambient pairing, and two different indices giving the two subspaces. Pullback along the point-group identification preserves the underlying linear map of the reflection. The tempered scalar values on those two subspaces must be opposite because their characters already agree on the residual generators and the one reflection supplies the remaining generator modulo the central relations.

The comparison model must match these inclusions and carry the ordinary or the componentwise data for `LocalAubertComparisonStatement`. The second assertion gives `ComparesPairs` in `LocalHalving` if such data exist for each pair. This implication leaves the existence of the decompositions, the matched duality and the tempered relation on the given packet table as inputs. In the componentwise case the two proportionality factors can differ.
