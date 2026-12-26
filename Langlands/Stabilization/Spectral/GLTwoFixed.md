# The discrete coefficient of rational GL₂ at one label

`GLTwoFixedStatement` specializes the splitting of the discrete term in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.5.1, pp. 1204–1206. It combines `FixedSeparationStatement` with the
exchange class and torus trace estimate in `GLTwoTraceStatement`.

The ordinary and pinned cases use common measured Borel data and proper
induction inputs. A real coordinate on the dual of the split height space
exists, and the ordinary assertion holds for every such continuous linear
coordinate. For the ordinary norm-one slice put \(k=f\). For the pinned
slice put \(k=f/2\). These factors come from `splitTest` at height zero.

`GLTwoFixedFormula` applies to every level, finite set of places, label
and family of restricted tensor tests. The normalized discrete coefficient
at zero is the sum of the compression trace on `levelSelectedParts` and
\(\tfrac14\operatorname{tr}(X)\), where \(X\) is the proper fibre operator
on the indicated slice for \(k\). The unique proper pair has diagonal Levi
and exchange class. Its weight \(1/4\) is independent of the test normalization.

The formula includes trace integrability, trace class of the proper fibre,
and the identification of the integrated proper contribution with this
weighted trace for every realizing transfer and standard intertwiner.
`DiscreteTermSeparation` expresses the splitting for the whole test family.
The assertion concerns one label at a time and makes no summability claim
over labels of a common radius.
