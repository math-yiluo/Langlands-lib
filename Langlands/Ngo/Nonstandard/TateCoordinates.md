# Abelian quotient coordinates for strict local specialization

The abelian varieties in Ngô, Lemma 7.7.5, give geometric Tate spaces. The
spaces of exterior generators in the stalk comparison may use other
coordinates and even another universe. This module transfers the fixed
summand and its invariant complement between these presentations.

For linear equivalences $e:A\simeq A'$ and $f:B\simeq B'$,
`fixedSplitTateImage_congr` changes the two quotient maps $q,r$ to $eq,fr$.
A section of $q$ is precomposed with $e^{-1}$. The descended action is
conjugated by $f$, and conjugating back proves uniqueness. To treat an
arbitrary section $\beta$ of $eq$, apply the original splitting to
$\beta e$. The specialized images correspond under $f$, which transports
injectivity, fixedness and the invariant complement.

`HasLocalTateCaps.of_coordinates` also changes coordinates on both full Tate
spaces. Conjugating the local action and using the given intertwiner gives
the comparison with residue Galois on the generic coefficient fibre. In
the composite from the special abelian quotient to the generic one, the
inverse pairs of full Tate identifications cancel. This leaves the map used
in the intermediate extension hypothesis.

`HasPolarizedTateChart` specifies a smooth commutative group scheme with
geometrically connected fibres on a local chart, two geometric Chevalley
quotients, an alternating coefficient pairing inducing polarizations at
both points, and the compatible full and abelian coordinates. It includes
the residue comparison, a homological lift and the common intermediate
extension condition for the resulting cap operators. Its `localCaps` lemma
applies `SplitsAbelianTateFibers` to these data and then uses the coordinate
calculation.

On a strictly henselian local base with Noetherian underlying space,
`HasLocalTateCaps.of_strict` uses `strictLocalTateSplitting` to choose a
specialization by sections. For this specialization a polarized chart
comparison suffices to obtain `HasLocalTateCaps`. The construction of such
a chart and of the intermediate extension comparison remains an input.
