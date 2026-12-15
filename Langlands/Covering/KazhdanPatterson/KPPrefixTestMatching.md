# A common central measure for small tests and maximal contracting rays

`KPPrefixTestMatchingStatement` applies over a characteristic-zero
nonarchimedean local field to the positive-rank cover with the indicated
torus law for the Hilbert pairing or its inverse. Fix the Haar measure on
$F^\times$. There is one Haar measure on the covering center and one
identity neighborhood upstairs for the following two classes of tests.

* A covering Schwartz–Bruhat test may be supported inside that neighborhood.
* For any maximal two-block shape, let $t$ be its covered prefix element.
  Take a compact open subgroup $K$ inside that neighborhood satisfying
  `HasKPBlockIwahoriContractions` for this shape. A covering test may be
  supported in $K t^{2k} K$ for any positive integer $k$.

For each such test and each faithful coefficient character there is a
linear test $f$ giving `AreKPCentralAverageMatching` for every multiplicative
character of $F^\times$ with open kernel. The same $f$, divided by the
number of $n$-th roots of unity, gives `PowerTransfer.AveragedMatch`.

`kpPrefixTestMatching` derives this result from `kpContractingCentralMatching`.
Choose a compact open subgroup inside the inverse image of its neighborhood
and inside the determinant-power subgroup. Use this subgroup as the new
neighborhood. For small tests use the single block with scalar one, the
identity projector and the projected subgroup. For the second case,
strict monotonicity of block valuations gives contractions for every
positive power on $K$ and on arbitrarily small subgroups. Thus
`kpContractingConjugacy` conjugates each support point by an element of
$K$ into $(K\cap M)t^{2k}$ for the covered Levi $M$. The projection of
$K\cap M$ is compact and commutes with the block scalar supplied by
`kpPrefixContractingProjector`. That result also gives the projector and
shows that the projected power is an $n$-th power. This ensures the full
support lies over determinant powers, as required for matching.
