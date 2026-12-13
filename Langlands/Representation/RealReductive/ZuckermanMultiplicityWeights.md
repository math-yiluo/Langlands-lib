# Compact multiplicities as alternating sums of weight multiplicities

Let $t$ be a Lie subalgebra of $\mathfrak k$. Write $V_\chi$ for a simultaneous
weight space of the restriction of $\rho$ to $t$. Suppose $\mathfrak k/t$
has a finite ordered basis of weight vectors with weights $(\alpha_i)_{i\in I}$,
and the compact module $E$ has a finite basis of weight vectors with weights
$(\beta_j)_{j\in J}$. Assume all $V_\chi$ are finite dimensional. If the
relative cohomology with coefficients in $\operatorname{Hom}(E,V)$ vanishes
outside degree $q$, `signed_multiplicity_eq_weights` gives finite dimensionality
of the compact intertwiner space and the identity

$$(-1)^q\dim\operatorname{Hom}_K(E,\mathrm{space}(\rho,t,q))=
\sum_{U\subseteq I}(-1)^{|U|}\sum_{j\in J}
 \dim V_{(\sum_{i\in U}\alpha_i)+\beta_j}.$$

This is the weight expansion of the relative Euler characteristic. For the
Hom action, evaluating a map of weight $\chi$ on the $j$th basis vector
produces a vector of weight $\chi+\beta_j$. Conversely any such collection
extends by linearity to a map of weight $\chi$, as shown by `homWeightEquiv`.
The product dimension formula gives `hom_weight_formula`. Apply
`cochain_weight_formula` to these Hom weights and then use
`signed_multiplicity_eq_euler`. The cutoff is at least $q$, the cardinality
of $I$ and the dimension of $\mathfrak k$, so the next cochain space vanishes.
Finally `sum_by_card` groups all subsets by cardinality to identify the
alternating sum over degrees with the displayed sum.
