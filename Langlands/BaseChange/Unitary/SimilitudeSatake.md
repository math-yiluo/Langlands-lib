# The normalized Satake transform for unitary similitudes

The upper triangular group, its upper unitriangular radical and the diagonal torus are
actual matrix subgroups of the similitudes. A standard Levi imposes a consecutive
block partition in each coefficient factor. The partition on the conjugate factor
is its reversal, as the antidiagonal adjoint reverses the coordinates. At a fixed
factor this gives the reversal-symmetric partitions, with restriction-of-scalars
general linear blocks and a smaller similitude block when there is a middle block.
The multiplier remains a coordinate when there is no middle block. At exchanged
factors the partition on one factor can be arbitrary. In split rank three, for
example, the two factors can have shapes \((1,2)\) and \((2,1)\).

The adjoint sends entry \((i,j)\) to the conjugate of entry \((j^{\mathrm{rev}},
i^{\mathrm{rev}})\) in the paired coefficient field. It preserves upper triangularity,
so diagonal projection in the similitude equation shows that the diagonal part
has the original multiplier. Dividing by this part gives the upper unitriangular
factor in `mem_B_iff`.

In positive matrix rank over a Hausdorff topological multiplier ring, the Haar measures
give volume one to the respective intersections with the hyperspecial subgroup. For
torus conjugation on the radical, `mulEquivHaarChar` measures the factor by
which the measure of a set grows under the conjugation. The normalized integral uses the
positive square root of this factor and the unramified character evaluated on the torus
element. These are the conventions of Cartier, *Representations of p-adic groups*,
Corvallis Part I (1979), §4.2, formula (19), pp. 146–147.

In positive matrix rank the generator preserves diagonal similitudes, and they all commute.
Their ordered cyclic product is fixed by the generator. Fixed-point descent and
injectivity of scalar extension turn this product into the torus norm `torusNorm`.
`IsNormPair` requires equality at each unramified character of the base torus and
its norm pullback. Clozel constructs the field-case map on unramified characters
by abelian base change in *The fundamental lemma for stable base change*,
Duke Math. J. 61 (1990), proof of Lemma 5.1, p. 278. The torus norm realizes the
restriction of unramified parameters described by Kottwitz, *Base change for unit
elements of Hecke algebras*, Compositio Math. 60 (1986), p. 237. In the field case,
the character evaluations determine a spherical image by the Satake isomorphism
in Cartier, §4.2, Theorem 4.1 and Corollary 4.2, pp. 148–149. The descended cyclic
norm gives the same pair equation for cyclic products of fields.
[Clozel](https://doi.org/10.1215/S0012-7094-90-06112-5)

`IsUnitNormPair` gives this condition for the two hyperspecial indicators, the
spherical units in Kottwitz, pp. 237–239.
[Kottwitz](https://www.numdam.org/item/CM_1986__60_2_237_0/)
