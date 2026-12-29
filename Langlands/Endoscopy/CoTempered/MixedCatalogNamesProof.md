# Block names and determinants in a tensor catalog

`Langlands.Endoscopy.CoTempered.mixedCatalogNames` proves
`MixedCatalogNamesStatement`. It takes `MixedTensorNamesStatement` and
`MixedTensorParityStatement` as hypotheses. The construction keeps the same
Weil label when the two special linear lengths change, as in the summands
$\rho_1\boxtimes S_{2x}\boxtimes S_2$ and $\rho_1\boxtimes S_2\boxtimes S_{2x}$
of the auxiliary parameters in AGIKMS, §7.6. The determinant argument below
works directly with the catalog and the matrix characters.

## Choosing the blocks

For a realized packet case `c`, a tensor catalog `M` and packet coordinates,
`MixedTensorNamesStatement` gives a function `line` on all labels. Set
$$
D(b,l,m)=M.\mathrm{shape}^{-1}(\mathrm{line}(b),l,m).
$$
The tensor trace formula holds for the distinguished GL label and every label
of the inducing parameter at every key with compatible coordinates. The same
hypothesis identifies the original GL block and gives conjugate self-duality
of the exchanged GL block. `MixedTensorParityStatement` supplies good type
for allowed lengths and conjugate self-duality of $D(b,1,1)$ for each inducing
label $b$.

## Determinants on an ordinary tower

Define $\chi_b$ as the catalog determinant of the singleton $\{D(b,1,1)\}$.
Both determinant assertions in `MixedKeys.Names` assume `K = none`.
At the residual key, `ground` is then surjective and the conjugation acts
trivially. The map `q` in `PacketTable.OrdinaryDeterminants` is also surjective,
so it suffices to compare character values at $q(\mathrm{ground}(w))$.
The same hypothesis computes such a value as a product of matrix determinants.
Write $P_{b,l,m}(w)$ for the block matrix evaluated at $((w,1),1)$.

For an inducing label, `M.self_iff` realizes self-duality of $D(b,1,1)$ by
an invertible intertwiner. Taking determinants in its equation and cancelling
the determinant of the intertwiner gives
$\det P_{b,1,1}(w)=\det(P_{b,1,1}(w)^{-1})$. Thus $\chi_b^2=1$.

For each relevant label, evaluate the tensor trace formula at $w^k$ and
both special linear identities. Since the two identity traces are $l$ and $m$,
for all $k\ge 0$ this gives
$$
\operatorname{tr}(P_{b,l,m}(w)^k)=lm\,\operatorname{tr}(P_{b,1,1}(w)^k).
$$
`trace_pow_eq_sum_roots_charpoly_pow` expresses these traces as power sums
of the characteristic roots, counted with multiplicity. Neither matrix has a
zero root, so `multiset_eq_of_eventual_powerSums_eq` with threshold zero
identifies the first multiset with $lm$ copies of the second. Taking products
gives $\det P_{b,l,m}(w)=\det P_{b,1,1}(w)^{lm}$.
Each allowed block has an inducing label by `MixedKeys.allowed`. Induction
on the multiset of allowed blocks now gives the product of $\chi_b^{lm}$,
with one factor per occurrence and the empty product equal to one.

## Assembling the names

`MixedKeys.Names.ofTensor` uses the trace criterion from `starCatalog`, the
tensor traces and `M.exchange_trace` to recover the original blocks, the
exchange of lengths and the dimensions. We use `M.exchange` itself as `flip`.
The inverse law for `M.shape` gives the required shape for every label and
pair of positive lengths, including labels outside the trace hypotheses.

## Source for the two auxiliary parameters

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §7.6,
formulas for $\widehat\psi_0'$ and $\psi_0'$ in `agikms-2410-13504-v3`,
`2410.13504.tex`, lines 9816 and 9841, SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`.
