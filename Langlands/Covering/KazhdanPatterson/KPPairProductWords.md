# Block words of the uniform Jacquet module of a product of two factors

Let \(x\) and \(y\) be irreducible genuine representations of ranks \(pd\) and \(qd\) whose normalized
Jacquet modules along the uniform shapes are metaplectic tensor products of the irreducible
quasicuspidal letters \(\lambda_0,\dots,\lambda_{p-1}\) and \(\lambda_p,\dots,\lambda_{p+q-1}\), on
which the lifted \(n\)-th power of \(a\in F^\times\) acts by the scalars \(z_\lambda(i)\).

## Main result

`kpPairProduct_words`: let \(P\) be a product of \((x,y)\) at the central character \(\omega\)
(`IsKPInducedProduct` for the shape \((pd,qd)\)). Then

1. \(P\) embeds in the induction of an irreducible cuspidal representation \(A_0\) of the uniform
   covered Levi, and \(A_0\) is isomorphic to the reading of a metaplectic tensor product of the
   \(\lambda_i\) for \(\omega\);
2. the uniform Jacquet module of \(P\) has finite length \(\binom{p+q}{p}\);
3. its composition factors are counted, for every class predicate \(Q\), by the block permutations
   \(e\) with \(e^{-1}\) a shuffle of the two coarse blocks, through irreducible words \(W_e\) with
   block scalars \(z_\lambda\circ e\), each \(W_e\) the reading of a metaplectic tensor product of
   \(\lambda\circ e\);
4. every irreducible subrepresentation of \(P\) has a composition factor with block scalars
   \(z_\lambda\) in its uniform Jacquet module.

The auxiliary `kpPair_exists_inner` produces the inner tensor hypothesis of the pair refinement from
the Jacquet modules of \(x\) and \(y\).

## Proof

The statement specializes `kpProduct_uniformJacquet_words` and
`kpProduct_uniformJacquet_one_le_count_of_injective` (module `KPUniformProductCounts`) to the
refinement `kpPairCoarseRefinement`; the embedding in a cuspidal induction comes from
`kpUniform_coarseInduction_data_of_embedding` and the length from the Library's length formula for
inductions of cuspidal metaplectic tensor products of the uniform Levi. The words \(W_e\) are
identified with metaplectic tensor products of permuted letters through the lifts of permutation
matrices (`kpUniformPermutationLift`), which normalize the uniform covered Levi.

This is the covering analogue of the Bernstein–Zelevinsky description of the Jacquet module of a
product as a sum over shuffles.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §3–§5.
- I. N. Bernstein and A. V. Zelevinsky, Ann. Sci. ÉNS 10 (1977), §2.12.
