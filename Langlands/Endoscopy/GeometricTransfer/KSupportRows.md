# Component rows and the transfer on supported distributions

The component matching equations of Mœglin–Waldspurger, volume I, §§2.3–4, enter the transfer of §5.7 both on regular points and in support localization. This derived result relates those uses on a fixed real K-space diagram and a fixed system `Z.Fibers s O` of support fibers. The component equations use the intersections of $O$ with the components. Summing them uses the same $O$ in `KOrbital.sumTests_isTransfer`.

For `H : F.Matching L`, `H.rows` extracts the norm charts, rational representatives and transfer factors of `H.component`. For each elliptic datum, `Matching.isTransfer` proves the matching equations for the whole transfer on the common regular set. Indeed, every element of the invariant quotient is the sum of its components under the component inclusions, so the transfer equals the sum of its restrictions. The component matching equations then add by `KOrbital.sumTests_isTransfer`.

`Matching.unique` proves that the linear maps are determined by their component equations. On each component, continuity and density give determination on the stable quotient. At every regular row, the evaluation of either image is the same linear combination of source evaluations. Summing the resulting equalities gives uniqueness without a density hypothesis on the intersection of the row sets.

Consequently changing the support parameters while retaining the component rows preserves the transfer and its measured transpose (`transferGeom_eq_of_rows`). For the latter assertion, equality on the localized test spaces follows from surjectivity of localization and agreement on global tests. The auxiliary groups and the support spaces are fixed in this comparison.
