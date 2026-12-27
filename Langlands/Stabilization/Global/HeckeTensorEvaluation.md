# Evaluation of the auxiliary tensor on a component

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–135, considers the dependence of transfer on auxiliary data and the passage between a component and a $K$-group. The following is an internal criterion for the component chart used in `HeckeWeightedTransfer`. It concerns the auxiliary **target**, whose local component index is a singleton. The joint infinite test may depend on all archimedean variables at once.

Fix transfer data $E$ over a number field and an isomorphism $e$ from the group of a Hecke stage $X$ to the designated auxiliary group. `HeckeTensorEvaluationStatement` asserts that the linear map `onComponent` from the restricted tensor of target tests to functions on the adelic points of $X$ is injective. A `HeckeAuxiliaryRead.Chart` with this isomorphism exists if and only if the following two conditions hold.

* `Spans` says that the span of evaluations of elementary tensors is exactly the Hecke space of $X$. This includes membership of these products in that space.
* With this identification, `RespectsFactors` says that the stable values of two elementary tests at a common stage agree when their factors have identical normalized stable orbital integrals in each block.

For every chart, its reading map is bijective and its underlying functions are exactly `onComponent` for the isomorphism of that chart. The criterion leaves the analytic description of the Hecke space and the compatibility of its stable evaluations with orbital integrals as hypotheses.

## Construction and descent

`atBlock` evaluates the actual test function on the designated component. At a fixed adelic point the reference value is one outside a finite set. Indeed, the product identification gives integrality almost everywhere, the good levels there are the integral subgroups, and the normalized unit is one on its level. `tensorValues` therefore maps to the restricted tensor of scalar lines with reference one and applies `scalarEvaluation`. On an elementary tensor at any sufficiently large stage the result is the finite product of the block values. The stage bound may depend on the point.

`realize_blocks` prescribes arbitrary points on one stage, including the entire archimedean block, and puts the identity elsewhere. The restricted product identification realizes this tuple adelically. All omitted reference values are one. Since point evaluations separate each block, `FiniteTensor.productFunctional_separates` detects a nonzero finite tensor. Every restricted tensor has a finite representative, giving `onComponent_injective`.

`range_pure` identifies the range with the elementary span. For `respects_iff`, choose linear sections of the local orbital quotients on a fixed stage. Replacing each factor by the section of its class leaves the value on pure tensors unchanged. By linearity the map on the stage factors through the tensor of local quotients. `OrbitalFamily.classAt_eq_iff` then gives equality for all orbitally equivalent tests. Conversely, matching factors give equality of all orbital products on that stage. These results construct `toChart`. Finally `Chart.read_val` applies `RestrictedTensor.hom_ext_cofinal` at each adelic point, where the chart and the constructed map have the same product formula.
