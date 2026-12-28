# Stable descent on the auxiliary rows

James Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 73–74, applies Corollary 2.2(b) to the proper terms of (6.1) and combines the weights in preparation for (6.2). This module derives that expansion with the summation still ordered by the original stable auxiliary labels.

## Data for an auxiliary

In a resolved system, fix a case and an ordinary coordinate. For each `properRows` index, `ProperRow.Model` uses the extension of the specified auxiliary transfer onto its base group. The auxiliary coefficient family and label, presented with the kernel as central datum, must give exactly the `StableLeviLabel` selected by closure in `ProperRows`. Thus the identification includes the family, test space, basis, places and index. The model has a stable base and sum for this label, quotient choices, a further central extension and the elliptic transport and z-extension reduction to the latter.

`Model.Reduction` records the two branches of `StableReductionStatement` in the auxiliary quotient. The central branch requires `CentralData`. In the noncentral branch the extension preserves derived dimensions, and a stable lift to the extension must have `NoncentralData` on strict cases and a quotient comparison on one side. These include the period, support, grouping and lower transport conditions of that reduction.

`Model.Normalized` assumes finiteness of the outer group of the proper global datum and the normalization of the §7 weight. With `t` denoting `tamagawaFactor`, this weight is

$$|\mathrm{Out}_G(G')|^{-1} t(G)t(G')^{-1}.$$

Here the component and choice on the source are fixed for the sum, and the quotient ambient choice is taken on the component underlying the auxiliary stable base. The module takes this normalization as input. It does not establish an identification with absolute Tamagawa measures.

## Expansion

`ProperRow.expansion` takes the stable reduction, invariant Levi transport and descendant dimension statements, the p. 15 induction hypothesis on a specified set of cases, and the models, normalizations and reduction inputs above. `ProperRow.induction` restricts the hypothesis to each earlier group. Applying stable reduction there yields the quotient version of (2.9), with no use of the ambient stable descent conclusion.

`Model.expand` restricts the outer stable sum to global lifts with nonzero indicator. For these lifts the indicator equals one. `cancel_weight` cancels the nonzero factor of the auxiliary base against the numerator in the quotient ratio. `expand_lift` then distributes the remaining weight over the distinct unipotent labels of the global component orbit. Each summand contains

$$|\mathrm{Out}_G(G')|^{-1}t(G)t(G'_{d'})^{-1}
   |(G'_{d',+}/G'_{d'})(F)|^{-1}$$

multiplied by the actual descendant coefficient and the original ordinary transfer factor. The order in the denominator comes from the rational points of the component scheme. In particular, it need not be the cardinality of the orbit. The result is an iterated sum over proper rows, contributing lifts and orbit labels. Regrouping these terms over all descendant unipotent labels and proving the finiteness needed for that change of order are further steps.
