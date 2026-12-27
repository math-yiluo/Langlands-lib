# The stable trace for a fixed Levi

In Arthur, *A stable trace formula III. Proof of the main theorems*, (2.7), (2.9), the remark on p. 26 and (3.11)–(3.14), the stable terms are evaluated on unstable tests. This module carries out the fixed-Levi calculation starting from the family expansions in `LeviStableFamily`.

`StableFamilyData` records one datum, its localization of the stable basis, the local Levi family, and linear forms on each local test space. The coefficient $d$ satisfies the projected diagonal support condition. The kernel orders $k$ enter only for the principal datum. For that datum the lower local forms in $W$ kill the unstable subspaces. Otherwise $W$ and the table $R$ of the proper sum agree on the proper Levis. These are the lower comparison hypotheses. The data also specify the archimedean comparisons and the descent expansions used to restrict the finite places. The local maps $\sigma_i$ specify the unstable subspaces by their kernels.

`epsilon` takes ordinary factors from the base entries of $W$. At a place in `ellipticPlaces` the weighted entry is the full entry of $W$ in the principal case and the difference of the full entries of $W$ and $R$ otherwise, multiplied by the single-place coefficient. Its local domain is $J_i\cap\ker\sigma_i$ for the principal datum and $J_i$ otherwise. `base_stable` follows by applying lower stability to the base Levi. For a product with an unstable factor, `splits` combines the two calculations `stable_split` and `stable_omitted`. In particular the archimedean comparison for a principal datum is used only when that factor is unstable.

`form` constructs the global linear form by taking the principal expansion or the difference of the two family forms. `form_product` computes it on every product. `form_localized` identifies its values with the epsilon transform on the intersection of the two-place test space with the kernel of the global quotient $q$. The hypothesis on $q$ is that products go to pure tensors of the local images under $\sigma_i$. The product span theorem `twoPlaceZero_inf_ker` allows the proof to use generators with an unstable factor. At a missing principal domain the complementary product vanishes by `base_stable`. The version `localized` for a supplied linear form only requires its all-place expansion on these generators.

`ParabolicTerms.stable_family_trace` applies the latter result to every auxiliary datum of a given Levi. Assuming these expansions, local representatives preserving the two cuspidal places, and the stable trace inputs of `TraceExpansion`, it identifies the entire stable block with
$$
\sum_{M'}\iota(M,M')\,\widehat S^{\widetilde M'}
   \bigl(\varepsilon_M^{M'}(t)\bigr).
$$
Each term uses its own elliptic set of places. `LocalLifts.stable` gives a cuspidal representative and `hatStable_apply` with `geometricExpansion` gives the coefficient formula. Replacing each basis value by `localized` proves the equality under the sum. This calculation keeps the Weyl orbit factor outside the block. It does not construct the analytic local representatives or prove that arbitrary supplied weighted forms have the required all-place expansions.
