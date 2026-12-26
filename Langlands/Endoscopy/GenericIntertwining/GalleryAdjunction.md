# Opposite products and reflected adjunction along minimal galleries

This is a one-variable reduction for the nonarchimedean normalization
used in AGIKMS v3, §1.7 and Theorem 1.8.1. The additive products are
motivated by the inversion decomposition of AGIKMS §2.3. The opposite
products and adjoint tests are separate inputs, motivated by the
same-Levi normalization and laws in Arthur (2013), pp. 82–83,
(2.3.8)–(2.3.10), under the hypotheses of Proposition 2.3.1.

`SameLeviFamily.GalleryProducts` uses the chamber distance on a set of
parabolics with common Levi. It assumes the diagonal identity for the
unnormalized family and factorizations in both directions through a first
neighbor on a shortest path. Each identity may hold on its own dense open
subset of the complex line, as expressed by `CompactTesting.OnDense`.

## Opposite product

`GalleryProducts.plancherel` assumes a diagonal normalizer of one,
multiplicativity of the paired scalars for such a split and the
unnormalized Plancherel identity for adjacent pairs. It proves
`SameLeviFamily.PlancherelOn` by induction on the distance. For the path
$P,Q,\ldots,R$ the two factorizations place the composition from $Q$ to
$R$ and back between the two operators for the edge $P,Q$. The induction
hypothesis evaluates the middle composition and linearity brings the
scalar outside. The edge identity finishes the computation. Four dense
open loci suffice at this step. No scalar inverse is used.

## Reflected adjunction

`GalleryProducts.Pairing` expresses adjunction of the compact entries at
$z$ and $-\overline z$ in maps to inner product spaces. Given meromorphic
entries for all ordered pairs, `GalleryProducts.reflected` needs the
pairing only on accumulating sets for adjacent pairs. Each set may have
its own finite accumulation point.

`WeakContinuation.reflected_germ` first continues each scalar pairing
using the one-variable meromorphic reflection identity. Simultaneous weak
continuity in a punctured neighborhood of zero gives the pairing there for
all inputs at once. This permits evaluating the pairing on varying vectors.
The induction intersects the forward factorization locus with the reflected
reverse locus. On this dense open set near zero the intermediate compact
fiber identifications cancel and the two shorter pairing laws apply in
succession. Another use of continuation yields the full punctured germ.
This procedure requires neither a finite set of parabolics nor common
adjacent test parameters. The initial factorization, Plancherel and
adjunction hypotheses remain to be verified for any particular integrals.
