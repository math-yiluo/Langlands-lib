# Subsystem motion and full fixers

Let $n$ take $v$ to $w$ across a geometric change of chart by $g$, in the sense of `Chart.CarriesTo`. The following rules hold for rational elements $m$.

* `CarriesTo.left_iff` says that $mn$ takes $v$ to $z$ across the change exactly when $m$ takes $w$ to $z$ within the new chart.
* `CarriesTo.right_iff` says that $nm$ takes $v$ to $w$ across the change exactly when $m$ fixes $v$.
* If $n'$ takes $v$ to $z$ across the same change, `CarriesTo.fixes_iff` gives
  $$
  n'^{-1}mn\in K_v \quad\Longleftrightarrow\quad m\text{ takes }w\text{ to }z
  $$
  with $K_v$ the full fixer and the right side in the new chart.

The proofs add the rational character heights, cancelling the common geometric valuation by first combining it with the known height of $n$. For the geometric Lie bounds they use composition of the adjoint actions. In the forward direction of the first rule one substitutes the inverse action of $n$ to get all vectors in the new chart. The last rule applies the first two to $mn=n'(n'^{-1}mn)$.

`FacetExtensionStatement` concerns a chart with a subsystem containing the same geometric torus. Assume normalization inherited from a system of word vectors, a realized transport, and the Waldspurger prime bound for a bound on character rank. For two solutions of the **ambient** position equations, a rational element of the subsystem carries the first to the second in its own chart if and only if its image does so in the ambient chart. Both sides include the character-height conditions.

This formulation is motivated by the position comparison for the leading centralizer in Waldspurger, *Endoscopie et changement de caractéristique* (preprint), §§5.1–5.2, pp. 48–50. The common apartment allows one to compare the two actions by the equivariant embedding for the subsystem. Keeping the ambient position equations accounts for displacements central in the subgroup that affect the omitted root directions. Together with the last rule the assertion compares the full fixer in the subgroup to the preimage of a conjugated ambient fixer, as needed in *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1805–1806, formula (13).
