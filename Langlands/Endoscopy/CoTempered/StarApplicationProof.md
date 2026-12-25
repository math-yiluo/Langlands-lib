# Application of scalar induction to all distinguished summands

`starApplication` proves `StarApplicationStatement`, the conditional
application of the scalar calculation of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin (arXiv:2410.13504v3, Corollary 6.5.2 and §7) on one local system. The
proof only combines the implications collected in `StarApplicationLemmas` with
the hypotheses `StarLocalModels`; the one new mathematical content is two
strict degree bounds.

## Preliminary consequences

* The swap geometry part of `StarApplicationLemmas`, applied to the local
  system, the group, `PacketInput`, `TemperedInput`, the bijectivity of the
  tempered pairings and the assigned Aubert family, gives multiplicity freedom
  of the packet at every co-tempered key whose group is the given group or has
  strictly smaller degree.
* For every key in the induction range `InRange` and every presentation, the
  field `swap` of `StarLocalModels` gives a `SwapGeometry`, whose field `co`
  is co-temperedness of the inducing key.
* The catalog comparison `StarCatalogStatement`, applied to the packet
  coordinates and the ground-compatible block models, gives the
  `BlockTraceCatalog` and linear independence of the block traces at every key.
* With these, the field `rows` of `StarLocalModels` and the step, initial,
  shape, direct-sum and Jacquet implications, `StarBranchesStatement` gives
  `StarPacketSteps` on the domain `starScope L G dom`, the given domain
  restricted to co-tempered keys in the induction range.

## Two strict degree bounds

For a presentation `p` of a key `x` the field `balance` reads
`deg x = deg p.residual + 2 · Σ_j dim (p.gl j)`.

* If `p.t = 1` the sum has the single term `dim (p.gl 0)`, which is positive
  because it is the product of two positive dimensions. Hence
  `deg p.residual < deg x`.
* Let `GoodPart p q` hold with `q` a presentation of `y`, and suppose the bad
  part of the parameter at `p.residual` is nonzero. The degree of a key is the
  dimension of its block multiset (field `degree` of the packet table). The
  blocks at `q.residual` are the good blocks at `p.residual`, while the blocks
  at `p.residual` are the bad part, the good blocks and the duals of the bad
  part. A bad block has positive dimension, so
  `deg q.residual < deg p.residual`. Both presentations have one GL block, and
  these blocks are equal, so the two balance formulas add the same quantity
  and `deg y < deg x`.

In both cases the bound for `x` from `InRange` (`deg x ≤ deg G`) then gives a
strict bound by `deg G`.

## The stage at a one-block presentation

Fix `x` in range, a presentation `p` with `p.t = 1`, counting data `N` with
`Realizes p N`, and the `StarPresentationInputs` given by the field
`presentation`. A `StarStage` is assembled from the standard modules, the Weil
labels, the domain `starScope L G dom`, the catalog, the steps above and the
inducing, source and existence data of these inputs. Its three remaining
fields are proved as follows.

* Good inducing parameter. The selection lies in the given domain by the field
  `pure`, and `x` is in range, so it lies in `starScope L G dom`. The field
  `weil` of `StarLocalModels` then gives the Weil coordinates, which is the
  required `PureCoordinates`.
* Nonzero bad part. `StarDeletion` supplies the removed parameters, the
  induction comparisons and the split-plane endpoint; `StarLocalModels`
  supplies `StandardRange`; and `CompleteReducibilityStatement` supplies
  semisimplicity of every L-parameter of the Weil group of the selected field
  data. For a good image
  `Z`, the second degree bound gives `deg Z.y < deg G`, and `Z.ambientCo` is
  co-temperedness of the ambient key, so the ambient key is in range. With the
  domain membership from `StarDeletion`, the image lies in `starScope L G dom`,
  and `weil` applies to it, using that its residual parameter has no bad part.
  This gives `StarRemoval`.
* Diagram. By the first degree bound `deg p.residual < deg G`, so the
  multiplicity freedom above holds at the inducing key. The selected index
  identifies the paired map of the selection with the one-block operator. The
  refined diagram implication `StarRefinedStatement`, applied with the
  one-block, residual duality and regularity statements, the normalization
  from the field `normalized`, this multiplicity freedom and the refined data
  from the field `refined` of the inputs, gives the column and paths.

## Conclusions

For each splitting, `StarTestsStatement`, applied to the stage just built and
to the multiplicity freedom at `x`, gives `Distinguished`. The charts, factors,
normalization, swap geometry and the same stage construction form
`ScalarModels`, and `ScalarAssemblyStatement` then gives `Scalar` at every
co-tempered parameter of the group.
