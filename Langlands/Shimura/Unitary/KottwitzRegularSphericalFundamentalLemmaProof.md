# Regular spherical base change for Kottwitz's test functions

The theorem `regularSimilitudeSphericalFundamentalLemmaImpliesKottwitz` proves
[`RegularSimilitudeSphericalFundamentalLemmaImpliesKottwitz`](KottwitzRegularSphericalFundamentalLemma.md).
The local comparison is the one used to pass from the signed twisted orbital terms
in Kottwitz's formula (5.1) to the signed ordinary orbital terms in (5.2).
[Kottwitz 1992, §§4–5](https://doi.org/10.1007/BF02100620)

## Application to a test datum

`TestDatum.toUnramifiedExtensionDatum` uses the test datum's geometric chart and
extension of degree `localDegree p θ nfun * j`. It carries over the unramifiedness
in the CM field and the compactness and openness proofs for the two hyperspecial
levels. `SphericalBaseChange.toUnramifiedExtensionBaseChange` retains the two
Iwasawa data, the Hecke algebra map and its Satake identity.

The proof takes an arbitrary chart of `ChartFamily.all`, its test datum `D` and
base change `B`, and a regular semisimple element `γ` in the base group. It
applies the regular spherical fundamental lemma to the two converted data and
the function `D.phi`, whose image under the Hecke algebra map is `B.fj`. After
introducing the semisimplicity hypothesis in `StableOrbitalMatchingAt B γ`, the
result at `γ` has the required type by reduction of the definitions. This
supplies the representatives, integrability, signed orbital integral equality,
and vanishing off the norm image with the same choices of Haar and centralizer
measures. The regular spherical identities are the ones in Clozel's Theorem 1.1.
[Clozel 1990, p. 256](https://doi.org/10.1215/S0012-7094-90-06112-5)

## Restriction to regular semisimple elements

`IsRegularSemisimple.isSemisimple` constructs a conjugator in the geometric
similitude group. Each matrix coordinate has separable characteristic polynomial,
which splits over `PadicAlgCl p`. The proof chooses a diagonalization at each
embedding using `WeylTorus.exists_mul_eq_diagonal_mul`. It orders the embeddings
and takes the diagonalizing conjugator at the first embedding of each conjugate
pair. At its partner it chooses the inverse transpose with both indices
reversed. These choices satisfy the matrix equations for multiplier one. The
coefficient field is the whole algebraic closure, so the tuple is equivariant
for the automorphisms fixing that field.
`GeometricChart.exists_pointMatrices_of_equivariant` gives the similitude point.

Conjugation by this point gives a diagonal matrix at each selected embedding.
At its partner the conjugated matrix is the multiplier times the reversed
transpose of the inverse at the selected embedding, which is diagonal as well.
In dimension zero the identity point works because the matrix index set is
empty.

`UnramifiedExtensionDatum.StableMatching.regular` applies full matching at a
regular element using this semisimplicity proof. The remaining orbital clauses
are definitionally the same. `SimilitudeSphericalFundamentalLemma.regular` uses
this restriction for the image of an arbitrary spherical function and that
function. `SimilitudeUnitFundamentalLemma.regular` uses it for the two unit
functions, the characteristic functions of the hyperspecial subgroups.
[Kottwitz 1986, p. 239](https://www.numdam.org/item/CM_1986__60_2_237_0/)
