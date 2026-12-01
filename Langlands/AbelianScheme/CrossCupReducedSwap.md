# Tensors refining to a first Chern class under a reduced morphism interchanging factors

Setting as in `CrossCupReducedComparison`: \(R\) is a local Artinian
\(\mathbb Q\)-algebra, \(I\subset R\) an ideal with \(I^2=0\), and \(A,B,A',B'\)
are abelian schemes over \(R\) with finite affine covers \(U,V,U',V'\).

- `refinedFirstPullback_reduced_swap`: for a morphism \(n\) of the reductions of
  the products whose first component is a reduced homomorphism \(a\colon
  B'_0\to A_0\) applied to the second reduced projection, the corrected
  pullback along \(n\) carries the refined first projection pullback of
  \(A\times B\) to the refined second projection pullback of \(A'\times B'\)
  composed with the corrected pullback of \(a\).
- `refinedSecondPullback_reduced_swap`: the same for the second component
  \(b\colon A'_0\to B_0\) applied to the first reduced projection.

Both are instances of `refinedProjectionPullback_reduced`.

`tensorMap_deRhamPullbackH1_eq_neg_comm_of_pullbackIso`: let \(n_1\) reduce
\(a_1\times b_1\), and let \(n_2\) have first component \(a_2\) on the second
source factor and second component \(b_2\) on the first. Let \(n_1\) and \(n_2\)
pull a line bundle \(\mathcal L\) on \(A\times_R B\) back to isomorphic bundles.
Then for a tensor \(t\) whose cross cup product refines to the first Chern class
of \(\mathcal L\),
\[
(a_1^*\otimes b_1^*)(t) = -\,\mathrm{comm}\bigl((a_2^*\otimes b_2^*)(t)\bigr),
\]
where \(\mathrm{comm}\) interchanges the two tensor factors.

## Proof

On covers with chart assignments compatible with all four maps
(`tensorMap_compatiblePullback_eq_neg_comm_of_pullbackIso`):

1. `exists_refinementH2_crossCupH1_eq_neg_comm_of_pullbackIso` gives a
   refinement on which the two refined cross cup products are negatives of
   each other.
2. Refinement on \(H^2\) is bijective, by a global frame of relative
   differentials.
3. The cross cup product is injective (`crossCupH1_injective_abelian`).

For arbitrary covers, choose common compatible refinements of \(U'\) and \(V'\)
for the pairs \((a_1,b_2)\) and \((b_1,a_2)\). There
`deRhamPullbackH1_on_refinement` identifies the pullbacks. The interchange
commutes with tensor maps (`TensorProduct.map_comm`), and the tensor of the
bijective refinement maps is injective.
