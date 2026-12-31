# The elliptic torus unit and the two ordered Aubert sums

This internal rank-one application combines the nonzero unit transfer of
[PacketMatchingProof](PacketMatchingProof.md) with the fixed-table
[co-tempered character construction](LocalAubertComponentMatching.md).
The ordered tensor convention is that of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §1.6, pp. 21–22. The virtual product uses the calculation
in Theorem 5.4.1, pp. 102–103.

`TorusCoordinates` identifies the source with the symplectic plane group
$\mathrm{SL}_2$, the positive factor with a point and the connected negative
factor with the norm-one torus of a quadratic field. Each row must have a
regular torus parameter and two rational representatives. The three
comparisons are the stable evaluation of pure tensors, the weighted transfer
factor including the discriminant, and the individual orbital integrals.
They keep the Whittaker parameter, the additive character and the orbit
measures in the same coordinates as `Charts.torus_unit`.

Given `ComponentOrbital`, `ComponentOrbital.torus` first obtains a non-norm,
compatible orbit measures and a nonzero test on $\mathrm{SL}_2$ with nonzero
orbital difference somewhere. For any co-tempered key, representative and
ordered choice with these coordinates, the supplied chart must send its
supported normalized matches to table matches. The chart returned by
`ComponentOrbital` has this implication by `OnTable`. The theorem also
allows a separately supplied chart with this property.

The unit transfer gives a supported source test and a pair of connected
tests in the table. Pullback shows the source test is nonzero. The tensor
is one on the point times the torus. Passing through the table matching
relation puts the pair into the chart from the fixed-table character
construction. Its ordered identity and `OrderedPackets` give the point
character equality and the ordered virtual product with both side packet
prescriptions. This proves nonvanishing of the source test under the chart
hypotheses. It does not assert that the packet character value is nonzero
or construct the coordinate comparisons for an arbitrary table.
