# Proof on regular orbital spans

`exists_center_clearing` takes the product of the positive denominators
of the simple orbit scales. For each orbit its denominator divides this
product. Multiply the corresponding quotient by the numerator, which
is nonnegative by positivity of the scale, to get the required natural
power.

For any clearing, apply `fixedOrbitIndex` to the given matching. The
full and Levi products are exactly those of `matchedCenter`, so
`DualCenterData.latticeComparison` identifies the normalized kernel
order with the fixed lattice coefficient.

`pairedTransfer` gives the regular identity for the destination
evaluation. The image of the span under $J$ is the span of the images,
which are the generators of the second span by the prescribed action on
orbital generators. Compare the two linear forms $S$ and
$N.\mathrm{coefficient}\,(T\circ J)$ on the first span. On each
generator their equality follows by the evaluation hypotheses, the
coefficient comparison and the destination identity.
`LinearMap.eqOn_span` finishes the argument.

`regularDistributionTransfer` declares its universe parameters explicitly,
in the order in which `RegularDistributionTransferStatement` lists them,
and fixes the universes of the based data, evaluations and test spaces in
its binders accordingly.
