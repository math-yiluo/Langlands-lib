# A regular inducing vector on the initial Cartan

`SeriesCartan` records a θ-stable Cartan whose split part equals that of the
inducing pair `S`, a vector $X$ in its compact part, and two properties of
$X$. In the zero Levi, `HasSeriesVector` identifies $X$ with the ambient
trace-dual vector of the parameter of an embedded connected discrete series.
Every Cartan root vanishing on the split part is nonzero on $X$.

`nonempty_seriesCartan` obtains these data from cuspidality and an
irreducible discrete series of the zero Levi. In fact
`exists_regular_seriesVector` works on any Cartan with the required split
part. On the compact Levi Cartan, `exists_connectedDiscreteSeriesParameter`
supplies a regular parameter. Include its trace-dual vector in the original
Cartan. A root vanishing on the split part is imaginary by compact and split
decomposition, hence restricts to a Levi root by `isCartanRoot_restriction`.
Its value on the included vector has nonzero imaginary part by the formula
`rootPairing_eq_im_apply_corootVector` and regularity.

`realCorootSign` places the square of the reflection representative in the
inducing zero Levi. The square fixes the split part by involutivity of the
Cartan reflection and lies in the maximal compact subgroup. Centrality in
the zero Levi follows from `RealCartanRootTriple.corootSign_central`.

For a strongly orthogonal family of real roots with triples, the only further
root regularity test in `SeriesCartan.relativeFamily` concerns roots with
negative coroot sign vanishing on the common split kernel. The proof uses
`relativeCorootFamilyOfNegativeTests`. For positive family length $m$,
`SeriesCartan.hasFineInductionSum` applies `RelativeCorootFamily.hasFineInductionSum`
to imaginary induction of the discrete series on full real points. It requires
parity eigenvectors for the specified central signs, the exponent to vanish on
the selected coroots, connected ambient centralizers for proper prefixes, and
either the full group as first centralizer or commutant finrank at most
$2^m$. The resulting fine sum has length $2^m$.
