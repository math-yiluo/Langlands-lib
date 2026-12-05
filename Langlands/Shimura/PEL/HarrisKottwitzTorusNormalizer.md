# Diagonal torus normalizers in the Harris matrix charts

Kottwitz uses the Weyl groups of a common compact Cartan in the real unitary
group and its complexification to count the discrete-series members of the
archimedean packet. The real factors have signatures \((n-1,1)\) at the
distinguished place and \((n,0)\) elsewhere. This module computes the
normalizer actions for the signature matrix groups. See R. E. Kottwitz,
[*On the \(\lambda\)-adic representations associated to some simple Shimura varieties*](https://doi.org/10.1007/BF02100620),
Inventiones Mathematicae **108** (1992), pp. 655 and 659.

`HarrisTorusNormalizerStatement` describes both actions on the coordinate
lines. For \(\mathrm{GL}_n(\mathbf C)\) the action is surjective onto the
symmetric group and has kernel the diagonal torus. For the real group
`signatureUnitary n r` the kernel is the intersection with that torus, and the
image consists of the permutations preserving the two sign blocks. The
first isomorphism theorem then identifies the corresponding normalizer
quotients with those permutation groups.

To prove the kernel and image assertions, the Lean argument conjugates the
diagonal element that changes the sign of one coordinate. Its minus-one
eigenspace is a coordinate line, so a normalizing matrix must send each
coordinate line to a coordinate line. This gives a unique permutation.
Conversely a matrix with this support conjugates diagonal elements by
permuting their diagonal entries. The kernel consists of the matrices
whose permutation is the identity. Permutation matrices give all elements
of the complex image.

In the signature group, the diagonal entries of the preserved form give
the equation \(s_j |g_{w(j),j}|^2 = s_{w(j)}\), where \(s_j\) is the
signature sign of coordinate \(j\). Invertibility forces the norm square
to be positive, so \(w\) preserves the signs. Each sign-preserving
permutation matrix preserves the form and normalizes the compact
diagonal torus.

`range_harrisSignatureWeylPermutation` applies the real image assertion
at every place and uses `mem_harrisSignatureWeylSubgroup_iff`. In the
distinguished factor this means fixing the single negative coordinate.
The image is exactly the subgroup defining `HarrisWeylQuotient`.
