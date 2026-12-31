# The split-centre projection for products and proper Levi terms

Arthur, *The endoscopic classification of representations*, §3.1,
p. 123, uses the size of the imaginary infinitesimal character. The
specialization in §3.3, p. 144, (3.3.11)–(3.3.13) fixes this size and a
finite-place class together. `HeckeBlockRadiusStatement` gives a derived
calculation for the proper terms of §3.4, pp. 149–151,
(3.4.8)–(3.4.10), and of Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, arXiv:1206.0882v5,
§4.3, p. 94, (4.3.11)–(4.3.17). Use conjugate duality in the unitary case.
The [parameter conventions](HeckeParameter.md) specify the shifts and
the [block formulas](HeckeBlocks.md) specify the central projection.

## Two moments

Write \(d\) for the number of embeddings of \(K\) in \(\mathbb C\).
For a cuspidal label \(\pi\) of degree \(m\), `cusp` sums \(f\) of the
imaginary coordinates of its highest weights over all embeddings and
all \(m\) coordinates. For a formal sum \(s\), `total` sums these values
over blocks \((\pi,n)\) with multiplier \(n\). Both the half-sum shift
and the \(n\) exponents are real. Thus `moment` identifies this sum with
the sum obtained by applying \(f\) to the imaginary parts in `P.arch s`.
Put
\[
  Q(s)=d^{-1}\operatorname{total}_P(x\mapsto x^2,s).
\]
This is `square`. It is additive before projecting away the centre.

`Opposite` allows a permutation of embeddings for each cuspidal label
and a permutation of coordinates at each embedding. Under these
permutations the dual has negated imaginary coordinates. The total first
moment therefore changes sign and \(Q\) is preserved. A self-dual sum
has vanishing first moment. More generally, whenever this moment is zero
the scalar subtracted from every coordinate in the global projection
is zero, so the radius is \(\sqrt{Q(s)}\). In particular `parameter`
identifies \(Q\) of an actual parameter with the square of its size label.

## The two proper sources

For a lower label \(L\), `Compatible` requires duality in its own
parameter system and preservation of the cuspidal second moments by
the change of embedding. The relabelling in
[HeckeInduction](HeckeInduction.md) already commutes with duality.
Each \(s\) in `L.summands` is consequently self-dual, with
\(Q(s)=t_L^2\). For two such summands the resulting radius is
\(\sqrt{t_L^2+t_M^2}\).

For a GL part \(s\) and any self-dual \(r\), the radius of
\(s+s^\vee+r\) is
\[
  \sqrt{2Q(s)+Q(r)}.
\]
Here \(s\) alone can have nonzero first moment. Its contribution uses
the unprojected coordinates because the opposite first moments of the
two GL terms cancel in the full sum. The formula includes \(r=0\).

`Product` assumes complementary lower degrees and two nonzero stable
factors. `Levi` assumes a positive GL degree and the degree identity,
with either no residual group or a lower nonempty discrete fibre. In
each case one supplies compatibility for the lower labels, the indicated
identity for \(t^2\), and `P.Fits a` for every resulting sum. This last
condition includes unramifiedness and the polynomial comparison for the
representative \(a\) at almost all finite places. The local parameter and
standard transfer theories supply these compatibility and finite-place
inputs in applications. The identification of the spectral metric with
the indicated squared size is also a hypothesis.

For \(t\geq0\) the formulas recover the archimedean equality in
`P.Reads`. Addition of sums concatenates coordinates and multiplies
polynomials, giving `P.ProductSource` and `P.LeviSource` at
\((t,\operatorname{classOf}(a))\). If support and exhaustion hold in
strictly lower degrees and standard coordinates separate the ambient
classes, `heckeInduction` excludes both sources outside the parameter
image. Thus either set of data gives an ambient parameter with both
labels, without using exhaustion in the ambient degree.
