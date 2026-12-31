# The completed orbit list with ordinary integral labels

Let $A$ be an ordinary chart at $b$ in a local Lie family $U$. Over the completed maximal unramified extension $L$ let $J=T(L)$ for the centralizing torus of the chart. Fix geometric Frobenius. The index set of `completedOrbits` consists of pairs $(c,d)$ with $c$ a rational Levi class and $d$ an integral double coset for that class. This is precisely `U.OrbitCell b`.

The list is obtained from the rational chart of the completed transport constructed with `ambient_represents`. Thus `completedTest` supplies the integral Lie test on the quotient by the full integral subgroup. Frobenius on the embedded $J$ is induced by its coefficient action on $T(L)$, by functoriality of the map on points. The twist for $(c,d)$ is the transporter defect for $c$. Consequently `completedOrbits_index` gives the negative ordinary index of $c$ by `twistEquiv_defect`.

Write $K$ for the extension to $J$ of the common norm kernel in $T(F)$. For $i=(c,d)$ let $H_i$ be the preimage in $J$ of the stabilizer of the chosen representative in the quotient at fixed level. This is `completedLevel`. Under the standard normalization of $U$, the following statements hold.

* `completedLevel_le` gives $H_i\subseteq K$.
* `completedLabels` identifies the label type of the ordinary integral at $i$ with $K/H_i$ for any class coefficient function $\chi$.
* `completedLevel_volume` gives the measure of the corresponding region as $[K:H_i]$, viewed in the extended nonnegative reals.

The proof identifies the transported compact of the rational chart with $K$ using `geometricCompact_eq_completed` and maximality of the ambient torus. Extension is a topological embedding, and fixed group points descend. These are the two hypotheses used by `geometricLevel_le` and `geometricLabels`. The general `completed_volume` applied to the same chart gives the last formula. Thus the same representatives serve for the ordinary labels, the measure and the Frobenius classes needed in restricted products.
