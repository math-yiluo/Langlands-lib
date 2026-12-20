# Averaging connected transfers in two endoscopic factors

`Langlands.Endoscopy.Generic.CoupledRowsStatement` gives a sufficient
condition for producing `ClassicalPacket.SplitGerms` from a comparison
before averaging. The motivation is the passage to invariant tests in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets*, Remark 1.6.2(3), pp. 22–23, in the application
of endoscopic transfer in Appendix D.3. The conditions on individual Lie
algebra rows are an internal criterion for this passage.

Suppose a `GermComparison` already gives transfer on the connected tests
lifted by the specified coordinates, with Lie matching expressed as a
family of equations between weighted orbital integrals. The regular
orbital distributions on both sides must be invariant orbital measures
in the sense of `InvariantOrbital`. A `GermModel.OuterLift` of a group
automorphism is an involutive linear isometry for the Fourier pairing.
It intertwines the actions, respects the inverse chart near the identity,
and preserves each regular orbit in the germ. Require one such lift on
the source and one for each factor action on the product.

For each equation indexed by $i$, `CoupledRows` asks for an index $j$
and a scalar $z$ common to both sides of the equation. `RowTransport`
identifies the summands of row $i$ with those of row $j$ by a bijection.
The original weights are $z$ times the corresponding weights in row $j$.
For each summand, the lift takes the representative $x$ to
$h^{-1}\cdot y$, where $y$ is the new representative. `OrbitTransport`
relates the measures by the corresponding group and stabilizer maps.
The criterion is imposed twice, pairing the source action with each
factor action separately. The choices of $j$ and $z$ can differ between
these two applications.

The conclusion is existence of comparison data for matching after the
source average and the two independent factor averages. The statement
does not construct the initial transfer, the lifts or the row transports
for particular groups.
