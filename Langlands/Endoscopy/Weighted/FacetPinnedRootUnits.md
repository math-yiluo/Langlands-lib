# Unit factors of chart roots in a descended pinning

`Chart.exists_chevalleyLieCoordinates` gives the normalized expansion
needed in the split Lie lattice comparison. Assume the good characteristic
and rank bounds, a chart normalized by the ambient words, and a finite
Galois extension \(l/F\) with compatible valuation and embedding \(j\)
into the separable closure. The input over \(l\) consists of

* a split pinning with Levi coordinates for the chart labels,
* toral tangents with the specified character differentials whose images
  along \(j\) are the chart's toral vectors, and
* a vector in each specified root space over \(l\) mapping to the chart
  vector on that line.

The conclusion is a choice of `ChevalleyLieCoordinates` over \(l\) giving
the original expansion along \(j\) for every coefficient tuple. Each root
factor has order zero in \(l\). The hypotheses leave the descent of the
torus and individual vectors to a separate argument.

## Comparing the integral representations

The proof takes a split chart over the residue field using
`splitModelGood_of_pieces`. This chart is normalized by the same ambient
words. Its paired `OriginMatrices` with the original chart supply an
integral Chevalley representation with the simple labels of the original
chart. The origin construction uses the matrix representation on a lifted
copy of the original datum. `OriginMatrices.splittingData` restricts this
same representation along the composite of the label identification
from the pinning over \(l\) and the lift. The base must have the corresponding
simple labels. The weights then have the same ambient labels and the
first divided powers have the same integer entries. In particular the
root matrices agree after applying \(j\) to the entries over \(l\).

## Measuring the factors

`OriginMatrices.ord_root_coeff` compares a bracket-preserving matrix
representation over the separable closure with the residue representation.
Suppose the former takes the simple vectors to the pinned first divided
powers, agrees with the original matrices on the coroots, and has a
scalar coefficient on each of the other first divided powers.
The paired integral first divided powers give common representatives of
the corresponding root lines, including the negative simple lines.
`rootMatrixPropagation` now gives a common integral matrix for each
pair of actual root vectors. It uses opposite brackets for negative
simple roots and root sums to reach all other roots. This step accounts
for normalization by words in a larger root system.

The residue matrix of each root vector is nonzero by injectivity of the
pinned matrix map. Comparing the common first divided power with the
common matrix of the actual vectors gives valuation zero for each scalar
by `CommonMatrix.ord_eq_zero_of_smul`.

`OriginMatrices.ord_splittingData_root` applies this argument to
`pinnedMatrixExtension` for the pinning over \(l\). The toral tangent
formula gives the coroot matrices, and the pinned simple vectors give
the required first divided powers. The scalar conclusion transfers back
to \(l\) by `localFieldOrder_eq_zero_of_embedding`.

## Constructing the expansion

The proof transports the base of the original chart to the pinning
over \(l\) and uses `LeviCoordinates.RootVectors.pin` to choose its
simple vectors from the descended ones. This preserves the torus and the
labels. Each nonzero root vector has matrix a nonzero multiple of the
first divided power by `pinnedLieMatrix_root`. The comparison just proved
makes these factors units in the valuation ring. Since that first divided
power represents the derivative of the Chevalley root parametrization,
injectivity identifies the resulting scaled derivative with the given
vector. Finally, semilinearity of the Lie map along \(j\) gives the
formula for the toral vector plus the sum of the root components.
