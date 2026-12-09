# Block words of the uniform Jacquet module of a product of three factors

The three-factor analogue of module `KPPairProductWords`.

## Main result

`kpTripleProduct_words`: let \(x,y,z\) be irreducible genuine representations of ranks \(pd\), \(qd\),
\(rd\) whose normalized Jacquet modules along the uniform shapes are metaplectic tensor products of
consecutive runs of the irreducible quasicuspidal letters \(\lambda\), on which the lifted \(n\)-th
power of \(a\) acts by the scalars \(z_\lambda\). Let \(P\) be a product of \((x,y,z)\). Then the
uniform Jacquet module of \(P\) has finite length; for every class predicate \(Q\) its count of \(Q\)
is at most the number of block permutations \(e\), with \(e^{-1}\) a shuffle of the three coarse
blocks, for which \(Q\) holds on an irreducible word \(W_e\) with block scalars \(z_\lambda\circ e\);
and every irreducible subrepresentation of \(P\) has a composition factor with block scalars
\(z_\lambda\).

The auxiliary `kpTriple_exists_inner` produces the inner tensor hypothesis of the triple refinement.

## Proof

As for pairs: `kpProduct_uniformJacquet_words` and
`kpProduct_uniformJacquet_one_le_count_of_injective` (module `KPUniformProductCounts`) are applied
to `kpTripleCoarseRefinement` (module `KPTripleCoarseShape`), with
`kpUniform_coarseInduction_data_of_embedding` for finite length.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), §3–§5.
