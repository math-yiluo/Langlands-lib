# Comparing individual solutions of the transfer equations

The constant term assertion of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.11(i), pp. 95–96, motivates a comparison for a single source class. It is useful even when transfer has only been constructed for a subspace of source tests.

For a matching system `m` and an allowed target index $j$, `Matching.onClass` is the linear functional
\[
  x \longmapsto \sum_i m.\mathrm{coeff}(j)(i)\,\mathrm{eval}_i(x)
\]
on the source orbital quotient. Evaluation on the class of a test gives exactly `m.row` on that test. `m.Solves x y` says that evaluation of the stable class $y$ equals this functional on $x$ for every allowed $j$. Where these evaluations separate classes, `Solves.unique` gives uniqueness.

`Solves.eval_restrict` substitutes a finite linear combination for each source evaluation that occurs with nonzero coefficient. If the lower coefficients are the resulting combination scaled by the multiplier in the target restriction, this proves the lower equation. On a separating set it gives `Solves.compare` with any given lower solution. An empty ambient coefficient sum on such a set gives `Solves.vanish` for the restriction.

In the nonarchimedean characteristic-zero setting, `LocalMatching.solves_relevant` takes the row laws, compatible Levi data, a symmetry with a pair action and `SliceVariation` for the lower system. Given any ambient solution, its restriction followed by the symmetry action solves the lower equations for the source constant term. The proof intersects the dense common rows with the dense open interior of the paired locus. On this intersection `PairAction.coeff` transports the ambient coefficients, and `Compatible.sourceRow` gives the substitution on the source. The symmetry and Levi evaluation formulas supply the multiplier. Finally `solves_of_dense` passes to the whole lower row space by continuity, using stable local constancy for a representative of the restricted class and local constancy of the matching sums for a representative of the constant term. This proves existence at that particular constant term without presupposing a transfer map on the smaller group.
