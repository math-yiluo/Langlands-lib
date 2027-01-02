# Central powers and levels of a matrix cut

`LocalGroup.Cut.PowerData` describes an ordinary cut in the setting of
`LocalPrincipalOrdinaryRay`. It requires a closed matrix embedding with
the fixed point and block hypotheses of `Descent.FixedBlocks`, right
invariance of the two Haar measures, an element $\pi\in F^\times$ with
valuation strictly below one in multiplicative notation, and strictly
decreasing integral block weights $w_i$. The block scalar with entries
$\pi^{2w_i}$ must belong to the image of the acting group.

The valuations of these entries are strictly increasing. Thus
`Descent.ordinaryRay` supplies a central preimage `central` in the Levi.
By injectivity its image determines it uniquely. In particular, if the
scalar has a lift in the identity component, `central_mem_identity` puts
the central preimage there too.

## Chambers independent of the test

At power $k$ take the two `PowerChamber` tests of `WeightChamber` at
$\pi^k$. These depend only on the chosen matrix data. In `absorbs` the
compatible norm on the local field makes $\lVert\pi\rVert<1$, so the
compact estimate `BlockShape.weightRay` places the translated image of
every fixed compact set in this chamber for all sufficiently large $k$.

For two points in the chamber, `transporter` applies the intertwining
criterion of `BlockShape.powerChamber`. The matrix of any transporter
in the acting subgroup is block diagonal, which puts the transporter
in the Levi. This argument also applies to the centralizer and makes no
restriction to the identity component. The contraction criterion of the
same theorem gives convergence to the identity on the unipotent radical
via the embedding. A compact open stable subgroup as in
`LocalPrincipalRationalChamberProof` gives `Descent.Contracts`. Applying
`ParabolicChart.contractingJacobian` gives right invariance on the radical
and the Jacobian $\operatorname{root}(m)^{-2}$ at every chamber point.

## Levels

`levels` uses openness of the kernel of the inverse half modulus and
transports the ordinary ray levels along the cut's inclusion and radical
equalities. All sufficiently deep principal levels for a fixed test work.
They lie inside the identity component by continuity of the inverse onto
the embedded image and the principal level basis at one. The level
preimage in the Levi is compact. Apply the ordinary ray comparison to
the compact support, then enlarge the translated support to the matrix
chamber using `absorbs`. The root remains constant on the translated
level cosets. Together with right invariance this yields `StrictCoset`
uniformly on nonzero test values at all sufficiently high powers.

This is an internal application of the indicated matrix and descent
results to the slices in `OrderedPartition`. It does not identify an
arbitrary cut with a fixed point matrix model.
