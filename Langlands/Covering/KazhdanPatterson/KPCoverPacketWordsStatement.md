# Genuine packet weights in the discrete word expansion

`KPCoverPacketWordsStatement` fixes a genuine discrete reference summand for
the rank-two cover of twist zero, with a finite nonzero right-invariant
quotient measure. It gives a Lie group model on the pure archimedean subgroup
and a finite set of places. For every enlargement $V$, the reference has
tame fixed vectors outside $V$. With outside Haar measures fixed, one can
assign pairs at every outside place, with Hermitian pairs for the reference.

For a prescribed group central character, take the packet of genuine discrete
summands with that character and a common irreducible admissible local model
with the reference at every outside place. An orthogonal family $A$ in the
packet whose closed sum contains the packet extends to a complete orthogonal
discrete decomposition $B$. Use any `TraceCentralLabels` labelling $d$ for
$B$, local split data and Haar measures at $V$, and a Haar measure on the
archimedean subgroup. The statement supplies the norm and continuity
properties used to integrate the tests.

On the closed genuine label sum in the specified central sector, project to
the outside level, apply the adjoint square of an integrated archimedean
manifold test, and then apply the selected finite-place tests. Extend by zero
on the orthogonal complement. For any indicated local models of the members
of $A$, the following assertions hold simultaneously for all labels $a$ and
test functions.

* The extension is trace class. Its trace weights in $B$ satisfy
  `KPDiscreteWordSum` for the scaled traces obtained by applying the outside
  word operators. In particular the supported pairs are Hermitian with
  traces bounded separately at each outside place.
* On nonzero weights, membership in $A$ is equivalent to matching the
  reference traces and determinants at every outside place.
* The weight of $i\in A$ vanishes unless $d(i)=a$. At that label it is the
  product of the selected local character distributions times an
  archimedean `KPManifoldTraceFactor` for $i$. The latter uses a continuous
  isometric topologically irreducible action and the trace of the adjoint
  square for the same manifold test.

This internal statement combines `KPTamePacketExpansionStatement` with the
range and trace-class assertions of `KPCentralLabelTraceStatement`. Restriction
to the central sector preserves the relevant weights, so
`KPPacketLabelWeightStatement` supplies their factorization. The outside
conditions use `KPTraceCoverData.eventually_tameFixed`. The result concerns
the cover side of `KPDiscreteWordComparisonStatement`.
