# Coset tests at the two Arthur elements

This is a criterion for the graph comparison in [OriginSpan](OriginSpan.md), used for the unmarked branch of [WordCharts](WordCharts.md). It specializes the local endoscopic character relations of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.6 and 1.10.

## Passing to cosets

For a local group $H$ and a set of Schwartz–Bruhat tests $S$, `OnCosets` requires that for every compact open subgroup $U$ of the identity component there be a compact open subgroup $V\le U$ such that $1_{aV}\in S$ for all $a$ in the identity component. These are unnormalized characteristic functions. The inclusion permits equality, although some sets $S$ require a proper subgroup of $U$.

`LocalGroup.onCosets_iff` proves that for a complex submodule this is equivalent to containing every test supported on the identity component. Take a compact open subgroup in that component fixing the test on both sides, then pass to the subgroup furnished by `OnCosets`. Apply the [right-invariant expansion](../../Representation/Hecke/RenardTestDecompositionProof.md) of Renard II.3.5(ii). Its support equality puts every coset representative in the identity component, and the expansion gives membership by linearity. Conversely, if the submodule contains every such test, take $V=U$ since every $aU$ with representative in this component lies wholly in it.

## Applying the criterion

`OriginChart.graph` pairs a full test with its normalized constant term evaluated against the general linear character. This is a linear map. Pulling the span of `OriginPairs` back along it gives the submodule to which the criterion applies. `spanned_iff_cosets` follows.

`ArthurPairs` requires a single matching tensor on each side with `Factors.Linked` at the two actual Arthur representatives. For an `UnmarkedPair`, equality of the padded and target representatives allows the use of `pure_mem` on tests supported in the respective identity components. Support on the residual side follows from the chart's component condition. Thus `spanned_of_arthur` obtains `Spanned` from such matches on a cofinal family of cosets. No linearity of the matching choices, tensor relation for sums, or finite length of the induced representations is assumed. The existence of these matches is a hypothesis.
