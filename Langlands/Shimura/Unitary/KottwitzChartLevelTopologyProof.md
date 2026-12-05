# Compact open chart levels

`Langlands.Shimura.KottwitzLocal.chartLevelTopology` proves
`ChartLevelTopologyStatement` in `KottwitzTestDatumInputStatements`. It gives
openness and compactness for the chart level at a rational prime and for the
integral levels over the unramified extensions in the statement.

## The matrix order

The geometric chart identifies \(\overline{\mathbf Q}_p\otimes_{\mathbf Q} A\)
with a finite product of matrix algebras. This makes the scalar extension
finite-dimensional over \(\overline{\mathbf Q}_p\). Faithfully flat descent
of finite generation then gives finite-dimensionality of \(A\) over
\(\mathbf Q\).

Let \(S\) be the coefficient field with its \(\mathbf Q_p\)-algebra embedding
into \(\overline{\mathbf Q}_p\), and give \(B=S\otimes_{\mathbf Q} A\) its
module topology over \(S\). The embedding followed by the geometric chart
gives an injective \(\mathbf Q_p\)-linear map from \(B\) into the finite product
of copies of \(\overline{\mathbf Q}_p\) indexed by the matrix entries at each
embedding \(K\to\mathbf C\). By `PadicAlgCl.valuation_coe`, the order
`matrixOrder` is the preimage of the closed unit ball for the supremum norm.
The product is ultrametric, so the ball of radius one is open. The coordinate
map is continuous by finite-dimensionality, which gives openness of the order.

The coordinate map is a homeomorphism onto its image by the
finite-dimensional continuous linear equivalence theorem. The image is a
finite-dimensional normed space over \(\mathbf Q_p\), so
`FiniteDimensional.proper` gives compactness of its closed unit ball. The order
is the preimage of this ball under that homeomorphism and is therefore compact.

## The similitude points

Write \(\tau\) for the rational involution after base change to \(S\). When
\(n>0\), an identity matrix entry in the chart witnesses \(1\ne 0\) in \(B\).
Thus the scalar map \(S\to B\) is injective. It is a closed embedding by
`LinearMap.isClosedEmbedding_of_injective` over \(\mathbf Q_p\), and
`IsClosedEmbedding.units_map` gives a closed embedding on units.

The similitude equation on \((g,\mu)\in B^\times\times S^\times\) equates the
continuous maps \(g\tau(g)\) and the image of \(\mu\) in \(B^\times\). It defines
a closed subspace of the product. Under the closed embedding on the scalar
factor this subspace lies in the graph of \(g\mapsto g\tau(g)\). The graph
embedding then gives that `AlgebraInvolution.underlyingUnit` is a closed
embedding. `Submonoid.isOpen_units` and `Submonoid.units_isCompact` give
openness and compactness of the order units in \(B^\times\). Their preimage
under `underlyingUnit` is `integralLevel`, so it is open and compact in the
similitude points.

## The two coefficient fields

At the rational place, `Padic.adicCompletionEquiv` supplies the topological
\(\mathbf Q_p\)-algebra structure on `BaseField p`. The embedding into the
algebraic closure restricts to `baseEmbedding p` over \(\mathbf Q\).
The comparison `C.extendsChart` and the integrality equivalence `C.integers`
identify geometric integrality with integrality in the completed place
selected by each embedding \(K\to\mathbf C\). Every place above \(p\) occurs
by `harrisPlace_surjective`. Applying the resulting entrywise equivalence
to a unit and its inverse identifies the integral level with `c.level`.
For an extension \(X\), the same proof uses `X.embedding` and the topology and
continuous scalar action from `X.localData`.

For the local-field background, see Jean-Pierre Serre, *Local Fields* (1979),
Chapter II, §1, Proposition 1, p. 27, for local compactness of
\(\mathbf Q_p\) and compactness of its valuation ring. Chapter II, §2,
Proposition 3, pp. 28–29, discusses the finite-dimensional topology on
extensions of complete valued fields.
