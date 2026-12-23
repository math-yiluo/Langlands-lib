# The mixed packet step with both inner comparisons

`ComparisonRows.mixed` gives a conditional form of the mixed step in the proof of Lemma 7.6.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.6, p. 134. The case distinction uses the chain in §7.2. The conclusion is the mixed packet assertion `StarPacketMixed` used in `StarPowerModels`, together with the scalar equation for the original data.

`ComparisonRows` fixes the block coordinates and a pair of smaller presentations. It asks for normalization on the first presentation and [ordinary rows](MixedOrdinary.md) for each one-block inner presentation over the discrete remainder. Its [plane rows](MixedPlaneRows.md) are needed only over an empty remainder, for a split plane, with $b=1$ and $d=t=2$. These rows must work with the indicated torus weight.

The theorem works over the local Weil group of a $p$-adic field. It assumes these comparison rows for the smaller pairs in the chosen coordinates. It uses the smaller packet and component tempered hypotheses, the tensor catalogue and packet coordinates, semisimplicity and ordinary determinants, the bound on groups with abelian identity component of index two, the trivial endpoint and `BinaryInput`. The key, presentation, lift, case (c), plane, binary and tensor range results in the signature are hypotheses.

The tensor range result gives `StandardRange`, and `starCatalog` gives trace recognition. The key result supplies the two smaller presentations. For their unique GL position, [innerAlternative](MixedInnerAlternative.md) gives the following two cases.

* With an ordinary inner presentation, `OrdinaryRows.mixed` uses the two diagonal tempered packets and the realized comparisons to give both conclusions.
* In the plane case, the tensor catalogue gives the parity of a self-dual line. `Conditions.good` and `InnerKeys.goodLine` transport good type to the plane. The mixed block contributes at least two to the residual degree, which is bounded above by the smaller ambient degree. Thus component temperedness applies at degree two. [InnerKeys.weight](MixedPlaneWeight.md) constructs the required weight from the binary hypotheses. `Conditions.mixed` then applies the plane rows at that weight and yields both conclusions.
