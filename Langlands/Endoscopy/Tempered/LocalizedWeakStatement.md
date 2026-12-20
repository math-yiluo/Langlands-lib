# Weak comparison at a prescribed packet component

`LocalizedWeakStatement` is a conditional specialization of the restricted comparison argument of Arthur and Mok to the packet-table distributions in the setting of AGIKMS Appendix D. The test models, coordinate data and resolution hypotheses below are derived sufficient conditions. The result isolates a component from a sum. It does not establish the trace formula supplying the sum or the local packet and transfer input.

## Component and range

Fix a `TablePlace` $P$ on a presented tempered row, including the word $z$, normalized intertwiner, paired extension, endoscopic data and Haar measures. The lift of the Weyl part of $z$ is required to lie in the identity subgroup $H$. Write $x$ for the occurrence vector of the word. For the four presentations of the global and local sign groups and their Levi groups, assume `Signs.Comparison` in a specified regime. Use `Signs.Classes` to identify the active coordinates at the distinguished place. Require a raw vector $a_0$ whose coordinates are the class sums of $x$ and whose projection belongs to `InSum`.

In the regular regime `InSum` asks for a representative reflecting every multiplicity-two plane. In the two exceptional regimes it uses the full group. The comparison therefore needs a sum over precisely the selected range. Arthur (6.4.2) in its printed elliptic form alone cannot justify a sum over additional components. For Mok see (7.4.5–6) and Remark 7.4.2. The induction and range qualifications are described in `RestrictedComparisonStatement`. In the even orthogonal case require the determinant-one constraint on raw signs. No such constraint is imposed by this result for unitary data.

The lifts of `Simultaneous.Family` are indexed by the global summation set. The embeddings in `Signs.Coordinates` identify the indexing components and read localization on every raw vector. `AtPacket` says that on any raw vector and any occurrence representative with those class sums, belonging to the indicated fiber is equivalent to having the packet image of $x$ in the full quotient.

## Analytic and local hypotheses

* Require `Family.Inputs` and the summed identity `D.comparison.Summed`. The former supplies local transfers, comparison at infinity and matched spherical units away from the retained places. The latter is a single identity summing differences over all indices on each allowed global test.
* Assume `Signs.Covers` for the real Levi packets, with independent local traces on nonempty test spaces mapped to the archimedean tests. Require their expansion `TraceData.Expands` of the actual matrix traces in coordinates obtained by subtracting the selected global index and inverting an injective Levi map induced by the determinant vectors.
* At the distinguished place and each retained finite auxiliary place use `LocalDetection`, allowing either the equivariant block resolution of `Detection` or the parabolic two-coset description of `TwoCoset`. Each includes its own Whittaker and surjectivity hypotheses.
* The expansion and finite test models are required at indices for which both the normalizer and semisimple lifts localize at the prescribed packet component. `BlocksAt` resolves the actual local carrier by residual occurrences, with normalized operator diagonal given by the paired maps divided by the ambient index. The action on included vectors is the integrated action of the averaged zero extension. `MatchedAt` adds models for both ordered connected factors, each with its own index and pairing, a product formula on tensors and preservation of matching. Auxiliary places need only the operator data. These models identify the two sides separately.

## Conclusion

There is a global index localizing at the projection of $a_0$ and a single $e\in\mathbb C^\times$ such that the local stable value is $e$ times the local operator trace for all matching tests. For that same $e$, with $s=x+s_\psi$, every supported table test $f$ and every matching ordered test pair $h$ satisfy

$$
  (P.D.E\ P.x\ s).\mathrm{value}(h)= e\,P.R.\mathrm{value}(P.p,P.z,f).
$$

This is `TablePlace.WeakWith`. No generic normalization of the scalar is concluded or assumed.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
