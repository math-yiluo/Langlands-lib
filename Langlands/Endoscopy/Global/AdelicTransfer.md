# Finite and adelic ordinary transfer

Arthur, *A stable trace formula I*, §4, pp. 61–65, uses the product
of local factors and transfer to the stable quotient. Fix a
[realized setup](TransferSetup.md). `TransferData` chooses an exceptional
set \(E\) containing the ramified places, local normalized factors,
rational transversals and orbital measures. Its good-place conditions
include integral hyperspecial levels and unit Haar volumes outside \(E\).
In particular the auxiliary unramifiedness condition in `good` supplies
a reductive integral model for the chosen target level at such places.
All test spaces here precede restriction to a height domain.

## The relations

`IsTransferAt D V f g` requires \(E\subseteq V\) and the product row
equations of [PlaceMatching](PlaceMatching.md) on all strongly regular
rows. At infinity a row acts on joint smooth tests using the product
of quotient measures. At finite places the ordinary and stable forms
are the prescribed local ones. All equations extend by linearity in
the tensor spaces. The factors in these equations multiply normalized
orbital integrals. The identification of the supplied factors with a
particular global normalization is separate from the graph theorem.

`IsTransfer D f g` uses the restricted tensor product. By `isTransfer_iff`
there is a finite match whose extension by the reference tests gives
\(f\) and a test stably orbitally equivalent to \(g\). Indeed every
stage is obtained from a finite set of places containing \(E\), since
adding to \(E\) all finite places of the stage recovers its blocks.
`includeAt` extends a given match. `pureAt` and `pure` start from
classical local equations, using the conversion with the full
discriminant ratios and the same quotient measures at each place.

## The induced maps

`TransferData.Hypotheses` assumes local transfer and determination,
including at joint infinity, and the fundamental lemma for the units.
`inputs` combines these with the good-place data. The tensor results in
[MatchingTensor](MatchingTensor.md) now give `graphAt` and `graph`. For
example the latter gives the equivalence
\[
  \operatorname{IsTransfer}(D,f,g)\quad\Longleftrightarrow\quad
  [g]_{\rm st}=\operatorname{transfer}_D([f]_{\rm inv}).
\]
The maps are linear on the orbital quotients, so the result depends
only on the source class, independently of tensor decompositions.
`enlarge` proves compatibility with extension to a larger finite set.
`existsAt`, `exists_transfer`, `uniqueAt` and `unique` express existence
and uniqueness up to the full stable orbital equivalence. Lastly
`transfer_unique` characterizes the linear map by the relation.
