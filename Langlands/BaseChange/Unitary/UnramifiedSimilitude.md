# Local matrix models for unitary similitudes

`SimilitudeModel` takes the matrix product, adjoint, and integral order of `UnramifiedUnitaryDatum`
in standard antidiagonal coordinates. The scalars fixed by the coefficient involution are the
multiplier algebra. `G` uses `AlgebraInvolution.similitudes` with that scalar algebra, and
`unitaryEquivKernel` identifies the existing unitary group with the multiplier-one subgroup.
For positive matrix rank over a Hausdorff topological multiplier ring, forgetting the
multiplier is a closed embedding. A diagonal entry of the matrix unit times its adjoint
determines the multiplier through the scalar embedding. In this setting the level is the
compact open preimage of the integral matrix units.

The hyperspecial normalization is the one in Kottwitz, *Base change for unit elements of Hecke
algebras*, Compositio Math. 60 (1986), pp. 237–240, `kottwitz-1986-base-change-unit-elements`,
SHA-256 `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`.
[Numdam](https://www.numdam.org/item/CM_1986__60_2_237_0/)

`UnramifiedEtaleCoordinates` gives the multiplier algebra above the base field as a finite
product of fields whose normalized discrete valuations restrict to the base valuation.
`UnramifiedSimilitudeDatum` uses the rank-two coefficient algebra over the base field and
identifies the upper coefficients with its scalar extension by this product. The tensor
coordinate equation specifies the two inclusions in that identification. Each upper matrix
component uses a field embedding from a base component. Its entries therefore use the
same separability criterion after extension.

On the coefficient algebra the generator acts on the first factor of the tensor product.
It fixes the base coefficients and commutes with coefficient conjugation, which fixes the
multiplier algebra. The antidiagonal form has entries zero and one, so this action and
the extension of coefficients respect the same adjoint. In positive matrix rank the
action induces a multiplicative automorphism of the upper similitude group. The fixed
coefficient algebra descends by writing a tensor in a basis of the base coefficient
algebra and descending each fixed scalar. The proof for similitudes descends the matrix
and its inverse, and the multiplier and its inverse. Injectivity of extension then
reflects the similitude equation.

`norm` is the ordered product of the translates of an upper similitude. Its multiplier is
the product of the translates of the original multiplier, hence the image of the determinant
norm `scalarNorm` by `IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`. The cyclic datum and
ordered norm express the base-change convention of Clozel, *The fundamental lemma for
stable base change*, Duke Math. J. 61 (1990), pp. 255–256. The product coordinates include
split coefficient and multiplier algebras. Arthur and Clozel, *Simple algebras, base
change, and the advanced theory of the trace formula* (1989), Chapter I, §5, pp. 48–49,
give the cyclic product norm. [Clozel](https://doi.org/10.1215/S0012-7094-90-06112-5)
