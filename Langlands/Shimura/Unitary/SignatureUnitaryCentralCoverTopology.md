# Topology and measure of the scalar central cover

Let \(U\) be the unitary group of the standard diagonal Hermitian form in
dimension \(n\), and let \(S\) be its determinant-one subgroup. The homomorphism
from \(\mathbb T\times S\) to \(U\) sends \((z,s)\) to the product of the
scalar matrix \(zI\) and \(s\).

`signatureDeterminantRootLocus` consists of the pairs \((z,g)\) in
\(\mathbb T\times U\) with \(z^n=\det g\). It is closed by continuity of the
power and determinant maps. `signatureUnitaryCentralCoverGraph` identifies
\(\mathbb T\times S\) homeomorphically with this locus. The forward map
keeps \(z\) and multiplies \(s\) by \(zI\). The inverse keeps \(z\) and
multiplies \(g\) by \(z^{-1}I\), which has the effect of removing the
determinant.

The scalar cover is proper because it factors through the closed inclusion
of this locus followed by projection along the compact circle. In positive
dimension it is surjective, hence a quotient map. It is also open, since the
preimage of the image of an open set is a union of translates of that set by
kernel elements.

`isHaarMeasure_map_signatureUnitaryCentralCover` applies the Haar pushforward
theorem for proper surjective homomorphisms to this cover. The measure
results use Borel structures on the two matrix groups.
`signatureUnitaryCentralCover_memLp_iff` compares a continuous complex-valued
function on \(U\) with its restriction to \(S\), assuming its norm is
unchanged by multiplication by \(zI\) on the cover. The proof pulls back the
function, compares norms with the restriction composed with the second
projection, and uses that this projection preserves measure when the circle
has probability measure. The measure on \(U\) is the pushforward of the
product measure and the measure on \(S\) is its specified s-finite factor.
