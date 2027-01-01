# Simple-fibre and marked models on the comparison base

This is a reduction for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.8.3–8.8.7. The comparison on simple fibres precedes the support argument and the application to a parameter with prescribed singularities. A specialization of the latter kind need not be transverse everywhere.

For a point $x$ of $Z$ over a finite extension $E/k$, `parameterSection` pairs $x$ with the identity of $\operatorname{Spec} E$ to form an $E$-point of $Z_E$. `parameterSection_fst` gives its first projection. `parameterPoint` takes the corresponding finite point of $Z_E$.

`CameralChartData.HasFiberModels` uses a common affine representative of the two section functors, with a morphism from $Z$ to that representative. On $Z_E$ it requires two kinds of geometric input for a pair of complexes.

* On smooth irreducible affine opens of simultaneous lissity, simple geometric sections at the finite-point lift give the torsor stalk models of `HasSimpleTorsors`.
* Around each point there are marked realizations of the two perverse gradings on a common flat neighbourhood, with both defect bounds at the chosen lift. One auxiliary finite or geometric field works for the neighbourhoods.

`TracePair.HasFiberModels` asks for such complexes over the field of the pair and for the stable Frobenius-equivariant realizations of the two products at `parameterPoint`.

`TracePair.parameterFiberThreshold` shows that these models provide `IsParameterFiber` for sufficiently positive twists. The curve is smooth, proper and geometrically connected over a finite field. The affine representative is locally noetherian. The separated finite type comparison scheme is geometrically integral over the ground field and flat over the representative. Thus $Z_E$ is integral, and its projection to $Z$ is flat by base change of a field extension. The composite to the common representative is flat, so `simplePointwiseThreshold` supplies the required open and pointwise comparison data. The section above supplies the rational point with the specified projection. The bound is independent of the field extension and the parameter. The geometric models and the stable realizations remain hypotheses.
