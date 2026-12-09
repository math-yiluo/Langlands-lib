# Counting the uniform Jacquet module of a product by block scalars

`kpScalarWordClass hd mU a μ` is the predicate on isomorphism classes of irreducible
representations of the uniform covered Levi saying that every block \(i\) acts by the scalar
\(\mu_i\) (`HasKPScalarAt`). This module counts, by these predicates, the composition factors of the
uniform normalized Jacquet module of a product.

## Setting

Let \(P\) be the normalized induction of a metaplectic tensor product \(\tau\) of factors
\(\pi_i\) along a block shape \(B\) that refines (by `S`) to the uniform shape with \(m\) blocks of
size \(d\). Assume that the normalized Jacquet module of each \(\pi_i\) along \(S_i\) is a
metaplectic tensor product of fine factors on which the lifted \(n\)-th power of \(a\) acts by
scalars \(z_f\), and that the refined Jacquet module of \(\tau\) is irreducible. For the two upper
bounds below assume moreover:

- (`hvan`) the Jacquet module of \(\tau\) along every standard Levi subgroup of the covered Levi of
  \(B\) that does not contain the uniform Levi vanishes; in root-subset terms, for \(R\) contained in
  the roots of \(B\), a nonzero Jacquet module along \(R\) forces \(R\) to contain the roots of the
  uniform shape;
- (`hfin`) the uniform Jacquet module of \(P\) has finite length.

The vanishing premise cannot be dropped, as the linear group already shows. For \(\mathrm{GL}_4\)
with \(B=(2,2)\) equal to the uniform shape, take the irreducible factors \(1\times\nu^2\) and
\(\nu^4\times\nu^6\) of \(\mathrm{GL}_2\); the refined Jacquet module of their tensor product is that
tensor product, which is irreducible. By the geometric lemma (Bernstein and Zelevinsky, §2.12) the
\((2,2)\) Jacquet module of their product has six irreducible graded pieces, one for each two-element
set of the four characters, while there are only two \(B\)-shuffles. Here the Jacquet modules of the
factors along the torus do not vanish.

## Results

- `kpProduct_uniformJacquet_words`: there are irreducible representations \(W_p\) of the uniform
  covered Levi, for the block permutations \(p\): \(W_p\) is the block-permutation word of the
  refined Jacquet module of \(\tau\) along \(p\), and block \(i\) of \(W_p\) carries the scalar
  \(z_f(p(i))\). For every class predicate \(Q\), the count of \(Q\) in the uniform Jacquet module of
  \(P\) is at most the number of permutations \(p\) whose inverse preserves the order of the blocks
  inside each block of \(B\) (the \(B\)-shuffles) and with \(Q\) true on the class of \(W_p\).
- `kpProduct_uniformJacquet_count_le`: the resulting bound for the predicates `kpScalarWordClass`:
  the number of composition factors with block scalars \(\mu\) is at most the number of
  \(B\)-shuffles \(p\) with \(z_f\circ p=\mu\).
- `kpProduct_uniformJacquet_one_le_count_of_injective`: an irreducible subrepresentation \(T\) of
  \(P\) has a composition factor with block scalars \(z_f\) in its uniform Jacquet module: by
  Frobenius reciprocity the refined Jacquet module of \(\tau\) is a quotient of it.
- Auxiliary: `hasKPScalarAt_pullback_flatten` (block scalars read on the standard covered Levi of
  the flattened shape) and `coverScalarPower_action_of_heq` (scalars along a transport of ranks).

## Proof

The words come from `kpUniformJacquet_coarseInduction_pieces` (module
`KPUniformCoarseInductionJacquet`) applied to the coarse Levi of \(B\); the block scalars of the
refined Jacquet module of \(\tau\) are computed by `refinedCoveredFineJacquet_innerScalar_apply`, and
the scalars of a word follow from `HasKPScalarAt.kpUniformWord`. The lower bound uses
`kpLeviJacquet_hasInducingQuotient` (Frobenius reciprocity).

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §5.5, Proposition 5.7, p. 1071 (geometric lemma) and §4 (metaplectic tensor products).
