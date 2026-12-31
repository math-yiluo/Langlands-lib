# Residual split rank for a descended standard geometric grading

`geometricResidualSplitRank` proves `GeometricResidualSplitRankStatement`.
Let \(C\) be a chart over \(F\) satisfying the one-chart hypotheses and
let \(L\) descend a standard geometric grading. Write \(H\) for the
identity component of the fixed group `L.C` over \(k\).

The proof applies `geometricResidualSplitRank_of_model` to
`geometricResidualModel`. The latter supplies a smooth integral model
\(\mathcal G\) of `C.G` over the valuation ring of \(F\). If \(\kappa\)
is the residue field of this ring, the model satisfies
\[
  \operatorname{rk}_k H
    \leq \operatorname{rk}_{\kappa} \mathcal G_{\kappa},
\]
where each rank is the split rank over the indicated field.

The reduction uses `LocalFieldIntegralModel.splitRank_specialFibre_le`
for the second inequality. Split tori of the special fibre lift over
the Henselian valuation ring. Passing to the generic fibre and using
its identification with `C.G` gives
\[
  \operatorname{rk}_{\kappa} \mathcal G_{\kappa}
    \leq \operatorname{rk}_F (C.G).
\]
Transitivity gives the required bound without any choice of a maximal
split torus of `C.G`.
