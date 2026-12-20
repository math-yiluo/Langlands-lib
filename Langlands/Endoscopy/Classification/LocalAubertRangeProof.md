# Co-tempered transfers with the indices of subgroups of points

`Langlands.Endoscopy.Classification.localAubertRange` proves
[`LocalAubertRangeStatement`](LocalAubertRange.md). It is the specialization
of `localAubertRange_of`, which derives the statement from
`LocalFactorsStatement` ([LocalFactors](LocalFactors.md)) and
`LocalAubertStatement` ([LocalAubertStatement](LocalAubertStatement.md)), to
their proofs `localFactors` ([LocalFactorsProof](LocalFactorsProof.md)) and
`localAubert` ([LocalAubertProof](LocalAubertProof.md)). The source is the proof of
Theorem 5.4.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
§5.4 (pp. 102–103), with the induction ranges of Hypothesis 1.10.4 (p. 32) and
Hypothesis 5.1.1 (p. 97). The Lean proof is a change of coordinates and uses no
further harmonic analysis.

Throughout, every table satisfies `TrivialEndpoint`. For a realized group $H$
write $c_H$ for `PacketTable.correction H`, which is $2$ at split
$\mathrm O_0$ and $1$ otherwise. By the first component of `localIndex`
([LocalIndexProof](LocalIndexProof.md)), the row index is $c_H$ times the
index of the prescribed subgroup of points.

## The induction ranges

`LocalSystem.character_row` and `LocalSystem.relations_row` compare the
character and intertwining relations of `L.row` with `PointCharacter` and
`PointRelations`. The table and the packets of `L.row` are those of `L`, so the
pairing assertion is unchanged. The two character relations and the
intertwining relation are converted by the last component of `localIndex`.

`LocalSystem.pointRanges` proves `PointRanges`.

* The packet inputs and the tempered inputs correspond term by term, by the two
  preceding equivalences. The tempered subset condition is the same on both sides.
* Assume `PointPacketInput G`. `PointTemperedInput G` gives `Supplement G` by
  forgetting the character relations, and by restricting to groups of degree
  equal to that of $G$. Conversely, let $H$ have degree at most that of $G$ and
  let $\varphi$ be tempered for $H$. The subset condition is part of the supplement.
  For the character relations, split the inequality of degrees into $<$ and $=$.
  In smaller degree the packet input gives the relations for every parameter of
  $H$. In equal degree with $H=G$ it gives them for the tempered parameters of
  $G$. In equal degree with $H\neq G$ the supplement gives them.
* For comparisons `C`, `LocalSystem.boundary` ([LocalBoundaryProof](LocalBoundaryProof.md))
  applied to `L.row` identifies `Hypothesis1104` and `Hypothesis511` of the row
  claims with the row packet and tempered inputs. Composition with the first two
  equivalences gives the point forms. Under `Below` and `Early`, `boundary`
  supplies both row inputs. Their point forms give `PointPacketInput` and, via the
  preceding item, `Supplement`.

## The two virtual transfers

`AubertRow.pointSum_eq` writes the point sum as $c_G$ times the row sum `sum`,
where $G$ is the realized group of the row. `AubertFamily.pointSideSum_eq` does
the same on a factor, with the correction of the factor's group, using equality
of that group with the group of the chosen twisted key.

`AubertRow.sum_scale` shows homogeneity on connected tests at representative
$0$: under `Virtual`, each virtual character at $0$ is a sign times the
character of the dual. A connected test satisfies the support condition at $0$,
and each character is linear (`map_smul`). The sum is therefore multiplied by $z$
when the connected test is scaled by $z$ (`PacketTable.scale`).
`AubertFamily.sideSum_scale` transports this along the equality of groups
`congrArg ECR.Parameter.group d.eq.symm`. The transport lemma is proved for an
arbitrary equality of groups, where it reduces to the identity.

* `AubertFamily.pointPrincipal_iff`: the row matching of `D.row` applies the
  original matching to the connected test scaled by $c_G^{-1}$. Reindex the
  connected tests by this bijection. The point sum at the scaled test is
  $c_G\cdot c_G^{-1}$ times the row sum at the original test. The twisted test
  and `T` are unchanged.
* `AubertFamily.pointEndoscopic_iff`: the row matching of `D.row` applies the
  original matching to the tensor multiplied by $z=c_G/(c_{H^+}c_{H^-})$
  (`tensorRatio`). Since the tensor is bilinear, this is the matching of the pair
  whose positive test is scaled by $z$. Reindex the positive tests by this
  bijection and keep the negative tests. The ambient point sum is $c_G$ times the
  row sum. The positive point side sum at the scaled test is
  $c_{H^+}\,z$ times the row side sum. The negative point side sum is
  $c_{H^-}$ times the row side sum. Since $c_{H^+}c_{H^-}z=c_G\neq0$, the two
  identities are equivalent. The component representative, the full test and its
  support condition are unchanged.

## The application

In `localAubertRange_of`, `Closed` at the degree of $G$ comes from the last
part of `LocalFactorsStatement` for the ambient table. The two factor degrees
add up to the ambient degree, so each is at most it. Under `DeligneTwist`,
co-temperedness passes to both chosen keys, since every key is presented
(`LocalSystem.presents`). Given `Virtual`, the two equivalences above are the
first two conclusions. For the implication, convert `PointTemperedInput` to the
row tempered input with `PointRanges`, and convert both point virtual transfers
to row transfers. `LocalAubertStatement` for `L.row` then gives the prescribed
pairing, `L.row.Character` and multiplicity freedom. `Assigned` and `Star`
involve only the table, which `L.row` keeps. `Normalized` and the twisted
distribution `T` involve only the twisted GL coset, its tests and its extended
character, which `Transfers.row` keeps; it changes only the matching relations.
So these hypotheses pass to `L.row` definitionally. `character_row` converts the character conclusion to
`PointCharacter`. Finally, two matching pairs for the same supported full test
have point products both equal to the ambient point distribution, by the second
character relation of `PointCharacter`, and hence equal to each other.
