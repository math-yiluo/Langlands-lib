# Reduction to discrete terms

In Mœglin–Waldspurger, *Stabilisation de la formule des traces (tordue)*,
vol. II, X.5.11, p. 1219, the full trace formulas depend on the set
of places $V$. `AdelicTraceReductionStatement` identifies their difference
with a single distribution on adelic tests. It also covers the analogous
calculation for the proper family in X.5.8, pp. 1217–1218.

Fix an exhaustive family `B`, its transfer inputs, a level containing the
ramification set, and an adelic test $f$ with the prescribed units outside
$V$. A `TraceExpansion` specifies a matching test $g_j$ for each datum in
`B.E V`, the values of the trace formulas, and the expansions of these
values into their discrete and proper parts. The proper parts use a
common `ProperExpansion`. The analytic invariant expansion is the input
from the twisted trace formula in X.5.2. On the stable side the expansions
are the inductive ones. The discrete distribution `disc` is supplied
separately so the reduction can be used before decomposing it.

## Induction inputs

* `Intervals` uses the local weighted character theory's
  `LocalComparison.Geometry` for the local comparisons required in the
  application. `GeometricInduction` assumes equality of the endoscopic
  and ordinary weighted orbital integrals on the regular indices of
  every pair $R\le L$ with $L$ proper in the supplied intervals. This
  is the proper geometric hypothesis of X.3.5, p. 1164, as used for
  unitary central character near the imaginary axis in X.4.5(ii),
  p. 1195. The intervals and their index sets are inputs.
* `WeightedTransfer` assumes the implication from this hypothesis to
  the individual global weighted character comparisons, including
  nonrelevant vanishing, of X.4.9, pp. 1201–1202. This implication
  belongs to local stabilization. The coefficient descent input is
  `TripletDescentStatement` of VI.6.5, pp. 708–710.
* For the full family, use the spectral induction hypothesis X.5.10,
  equality of projected coefficients on the proper Levis in the
  expansion. For the proper family on a null test, use `Inner`,
  including lower stability and stable weighted character vanishing.

## Conclusion

With $i_j$ the global coefficients and $j$ running over `B.E V`, one has

$$
I(V,\omega,f)-\sum_j i_j SI_j(V,g_j)
= I_{\rm disc}(f)-\sum_j i_j SI_{j,\rm disc}(g_j)
= I_{\rm disc}(f)-\operatorname{distribution}_B(f).
$$

The final expression uses the global transferred stable discrete traces.
Thus the difference for fixed $f$ is the same at every admissible level
and for every choice of matches satisfying the hypotheses. In the inner
case with the proper family this expression is `B.stableDiscrete A disc f`.
