# Diagonal trace weights for products of local factors

`IsKPCutIntegral` extracts the vector integral identity from the conditions
in `KPTraceCentralTest.RealizesCut`. Suppose a closed subspace $X$ belongs
to the family defining `kpDiscreteTraceWeight` and inclusion intertwines
its bounded action with the ambient representation. For an operator $T$
satisfying the integral identity, `kpCut_orthogonalCompression` computes
the compression to $X$ as the cutoff integral of the restricted action.
Indeed, the isometric inclusion commutes with the integral, and projection
back to $X$ undoes inclusion.

For a full test satisfying `HasKPTestProduct`, the compression formula
has three consequences.

* `weight` uses `operatorTrace_orthogonalCompression_add` to obtain
  `HasKPTraceValue` for the diagonal weight when $T$ is trace class.
* `weight_eq` identifies the weight with a trace value already computed
  on $X$ using `HasKPTraceValue.realized`. This allows a different
  representative of the same product with the same central data.
* `weight_zero` applies `HasKPTestProduct.zero_of_no_fixed` to the
  compression. A left invariant factor forces zero weight if the local
  admissible model whose occurrences separate vectors has fixed space of
  dimension zero at that compact open level.

The latter two results use the corresponding continuity, measure, central
triviality and surjectivity hypotheses and do not require $T$ to be trace
class on the ambient space. For the automorphic quotient of the cover,
`kpSummandQuotientAction_val` checks the intertwining identity by lifting a
quotient element. `KPTraceCentralTest.RealizesCut.summandWeight` then gives
the first consequence for each irreducible summand in the family.
