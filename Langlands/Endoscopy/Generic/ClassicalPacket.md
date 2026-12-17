# Connected packets and their endoscopic products

These data express the change from the classical packet conventions of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §§1.5–1.6,
pp. 19–23, to the connected calculation of Appendix D.1 and D.3,
pp. 180–188. They are inputs to the calculation for a constructed packet.

`ClassicalPacket` is indexed by a field, spectrum and block parameter.
It includes a tempered matrix parameter over the local Weil group with
its component quotient and a smooth packet on the rational group. In
using the construction one must supply the block and matrix realizations
of the same parameter and the spectrum for that group. The structure
does not recover either realization from the other.

For each Whittaker datum there are irreducible component group labels,
a full spectral packet and `ConnectedLabels`. The labels on the connected
packet give all the additive characters of the connected component
presentation. Their values agree with the matrix traces under the
specified group isomorphism. This includes the value one at the
identity. Only the labeling changes on the smooth packet. `GenericAt`
is `SmoothConjecture` for the corresponding normalization.

`Factors` has a split of the block parameter, two such lower packets and
the embedding data for ECR2. The two full packets at their respective
base data supply `Factors.datum`. `ProductData.characters` uses the
external tensor products of the two smooth representation families,
with admissibility and irreducibility given explicitly.

`Comparison` gives an instance of the regular character calculation of
D.3 for this product with product Haar measure. Each regular orbit on
the product side carries a pair of Whittaker data. The product
unipotent subgroup and character are formed from this pair.
The comparison field is identified with the rational base field.

On every matching pair, `realize` provides the test of the original
spectrum and the matching finite sum of tensors in the endoscopic
spectrum. `Factors.ExpandsTest` includes the pointwise tensor expansion
of the smooth function, the character restriction hypotheses for the
two factors, and the individual product trace evaluations for this
expansion. These are input compatibilities. The equality between a sum
over the original packet and a sum over the endoscopic product must
still be deduced using the character identity. In particular the full
even orthogonal character restriction must account for the averaging
convention of Remark 1.6.2, pp. 22–23.
