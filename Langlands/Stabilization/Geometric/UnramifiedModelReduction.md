# Unramified pinnings and descent of reductive models

This is an internal reduction of the local model implication used in
`KGroupAssembly.exists_of_localizations`. It combines the Library's
maximal split torus conjugacy, compatible pinning construction, smooth
model descent, and faithfully flat descent of reductivity.

## Pinning over a given splitting extension

Let \(G\) be connected reductive over \(k\), and suppose \(G_K\) has a
split maximal torus. If the centralizer \(T\) of a split torus in \(G\)
is a torus, then \(T_K\) is split. Indeed its largest split subtorus
is maximal split in \(G_K\) by
`IsLargestSplitSubtorus.isMaximalSplitTorus_baseChange`. Conjugacy with
the given split maximal torus makes this subtorus maximal among all
tori. Its inclusion into \(T_K\) is therefore an isomorphism.

If \(G\) is quasi-split, there is such a centralizer torus. The result
just proved supplies the splitting hypothesis of
`TorusCentralizerTorusData.nonempty_galoisCompatiblePinningData_of_isSplitTorus`.
This gives `IsQuasiSplit.nonempty_pinning_of_split_extension` over the
specified \(K\), with no finiteness assumption on the extension.

## Descent of the model

For a nonarchimedean local field \(F\), let \(E\) be its inertia fixed
field in the separable closure. `Langlands.GroupScheme.HasStableUnramifiedModel`
asks for an integral model of \(G_E\) over the integers of \(E\) with
reductive group scheme and integral image in \(G_E(E)\) stable under
every automorphism of \(E/F\).

`hasStableUnramifiedModel_iff` identifies this condition with existence
of a reductive integral model over the integers of \(F\). Base change
gives one direction, since the image of a base-changed model is stable.
For the converse, `IntegralModel.unramifiedSmoothModelDescent` descends
the smooth model and identifies its base change with the given model.
The morphism of integer spectra is faithfully flat and quasi-compact
by `valuationInteger_fpqc`, so `IsReductive.of_baseChange` applies.

Finally `groupUnramified.exists_reductive_model_of_pinned` uses the
pinning over \(E\) and the descent equivalence. It **assumes** a
construction of a stable reductive model over the integers of \(E\)
from a Galois-compatible pinning. The descent argument alone does
not construct that model.
