# The real centralizer slice of a regular elliptic Harris similitude

`spectralEllipticity_of_isElliptic` connects the torus definition of
`KottwitzPointCount.IsElliptic` to the criterion `KottwitzReal.IsElliptic`.
The criterion says that every eigenvalue in every real Harris chart has
squared complex modulus equal to the real similitude multiplier.

The complex representation for a real place is the corresponding general
linear projection of the complex similitude splitting. Its matrix on an
extended real point agrees with `KottwitzReal.pointMatrices`. The projection
is surjective on complex points, so complex scalar extension sends a point
of a central real subtorus to a scalar chart matrix. The similitude identity
in the signature chart then identifies the scalar's squared modulus with
the multiplier.

The containing torus splits over \(\mathbb C\). A single conjugation
diagonalizes the complex representation of this torus into characters.
On the largest real split subtorus, centrality gives the scalar matrix
identity, so the real norm of each diagonal character agrees there with the
multiplier character. Real characters of the torus are determined by their
restrictions to its largest real split subtorus. This gives equality of the
norm characters with the restricted multiplier on the whole real torus.
The roots of the chart characteristic polynomial are values of the
diagonal characters, giving the spectral identity.

`compactSpace_realSlice_of_isRegularElliptic` uses
`KottwitzGlobal.rationalRegularityInCharts` to obtain regular semisimplicity
in the chart. It applies
`KottwitzReal.isCompact_sliceCentralizer_of_isRegularElliptic` and pulls
compactness back along `KottwitzGlobal.centralizerSliceEquiv` to the real
centralizer slice \(|\nu|=1\).
