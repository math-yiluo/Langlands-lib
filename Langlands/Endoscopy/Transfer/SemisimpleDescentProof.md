# Proof of semisimple descent and localization of transfer

`semisimpleDescent` proves [SemisimpleDescentStatement](SemisimpleDescent.md). It applies `descentOfMatching` to `matching`, the proof of the [matching comparison](Matching.md) `MatchingStatement` in [MatchingProof](MatchingProof.md). `descentOfMatching` derives the statement from any proof of `MatchingStatement`. Apart from that comparison it uses only the hypotheses of the three assertions. These are the relative factor comparison, the chart data `LocalData`, a zero-dimensional target parameter space and the chart or empty-locus cover.

## The descent formula

`Chart.constants` proves the first half of the first assertion. In each nonempty branch take the ratio of the two nonzero factors at one pair. The cross-product identity of `Relative` gives the same ratio at every other pair of that branch, so $a_i=c_ib_i$. An empty branch gets $c_i=1$.

`Chart.expansion` proves the descent formula (1.7.1). Rewrite the ambient transferred sum, with the chart's representatives, as an iterated sum over branches and rational classes. This uses the bijection `classes` and `Fintype.sum_sigma`. Near $t$, replace each upper factor by $c_i$ times the lower factor. By `Restricts`, each ambient orbital integral $O_{j_i(x)\epsilon_i}(f)$ equals $O_x(h_i)$. Then factor out $w(p)$ and each $c_i$.

## Local existence

`Chart.localSum` proves the raw form of the second assertion. Let $h_i$ be the restricted tests and $c_i$ the constants of `Chart.constants`. `AtIdentity` gives lower stable tests $k_i$ with $\Phi^{st}_{k_i}=\Phi^{(i)}_{h_i}$ near the identity. The chart's lower rows $q(p)$ tend to the identity (`specializes`). Hence these equations hold eventually along the chart. They hold simultaneously because there are finitely many branches. The raw stable integral is a finite sum of integration forms, so it is linear in the test (`stableForm`). Apply `Lifts` to $\sum_i c_ik_i$ and get an ambient test $g$ with

$$
\Phi^{st}_g(p)=w(p)\sum_i c_i\,\Phi^{st}_{k_i}(q(p))=w(p)\sum_i c_i\,\Phi^{(i)}_{h_i}(q(p))=\Phi_f(p)
$$

eventually along the chart, using the expansion in the last step. `Chart.ambient` moves an eventual statement along the chart to the neighborhood filter `C.near t`, by `large`.

`descentOfMatching` passes to normalized rows with the conversion identities of `MatchingStatement`. They are instantiated with the local matching data and its measure compatibility. The normalized rows use the `NormData.consistent` transversals and the raw sums use the chart's representatives. The normalized stable orbital integral and the normalized row are the raw ones times the same factor, the square root `sqrtDiscriminant` of the discriminant at the projection of $p$. Multiplying the raw equation by it gives $O^{st}_p(g)$ equal to the row of $f$ at $p$ near $t$.

## Gluing

`compactSupport` bounds the target parameters where the row of $f$ can be nonzero. `OrbitParameter.support` gives a compact set $K\subset S$ containing the source parameter of every point whose orbital integral of $f$ is nonzero. Its inverse image under the map $T\to S$ is compact by `compact`. Let $p$ be a row whose target parameter lies outside this inverse image. By `compatible`, every source point in the matching locus of $p$ has source parameter outside $K$. So all of their orbital integrals of $f$ vanish, and the row vanishes by `LocalMatching.row_zero`.

For the third assertion, take a parameter $t$. If the matching loci are empty near $t$, the zero test matches, by `LocalMatching.row_zero`. Otherwise its chart gives a local match as above. `glue` turns the pullback-filter neighborhoods into open neighborhoods. On a zero-dimensional $T$ it applies `glueEvaluations` with the [stable cutoffs](../SimultaneousTransfer/StableCutoff.md) and the compact set of `compactSupport`. The result is a stable test matching the row of $f$ at every row. The existence equivalence of `MatchingStatement` turns this into `∀ f, ∃ g, Matches A.A f g`.
