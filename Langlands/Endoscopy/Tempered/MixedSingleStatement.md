# Single transfers for mixed GL cycles

`MixedSingleStatement` supplies the `HasSingleTransfer` input of
[`MixedRationalStatement`](MixedRationalStatement.md) from one-group
geometric matching in each of the three cases of
[`IsBlockCharacterSource`](GLCycleSourceStatement.md). The source and
target groups and their measures are those of the cycle in question.

## The one-group chart

Let $X$ be the group of one block and $Y$ the target of this cycle.
Write $M(f,h)$ for the geometric matching condition between tests on
$X$ and $Y$. The alternatives of `MixedSingle.Chart` specify the relation
`Single` on source tests and values, a distribution $S$ on $Y$, and the
individual matches required of $M$.

* In the ordinary case `Single` is the graph of the distribution character
  of an admissible representation. A measured group isomorphism identifies
  it with the pullback of a target model whose character is $S$. Every test
  matches its transport.
* In the principal case `Single` is [`PrincipalMatch`](PrincipalBlockStatement.md).
  A group isomorphism gives the source coordinates and a homeomorphism the
  target coordinates. The transported `Generic.tableStable` of the packet
  is $S$. Each principal match gives a match for $M$ by pulling both tests
  into the chart.
* In the composite case `Single` is [`CompositeMatch`](CompositeBlockStatement.md).
  The target coordinates identify $Y$ with the product of two packet groups.
  The distribution $S$ is the transport of the tensor of their
  `Generic.tableStable` distributions. Each composite match gives a match
  for $M$ with the entire finite sum of tensors on the target. The terms
  of this sum need not match individually.

The twisted branches use `connectedValue` with the kind index of each
packet. No replacement by a point index is made here.

## Conclusion and scope

Use the cyclic shift and final twist, ordered products, compatible measures,
centralizer comparison, closed orbit embeddings and weights of
[`HasSingleTransfer`](CycleFactorTransferStatement.md). Take $M$ to mean
equality for every regular row between the single twisted orbital sum at
the ordered products and the corresponding target factor sum. Then every
`Single f z` has a target test $h$ with $M(f,h)$ and $S(h)=z$. This covers
all the finite linear combinations in the two twisted relations. It
assumes the geometric comparisons and does not assert the existence of
endoscopic data, totality of matching or a twisted character identity.

## Origin

AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.10,
p. 30, defines the paired operator using matching orbital integrals.
Lemma 6.3.1, pp. 106–107, separates a single irreducible conjugate-self-dual
GL factor in a maximal parabolic. The statement here is a derived step for
the more general cycle comparison motivated by Appendix D.2, pp. 181–182.
It uses ordinary character transport and linearity of orbital integrals
and stable distributions. The composite case uses the finite-sum matching
convention of `CompositeData.Matches`.
