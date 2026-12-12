# Reduction of the exponent formula for a quasicuspidal lift

`KPCuspidalLiftExponentReductionStatement` is a conditional formulation of
the argument for Proposition 3.14 (3) of J. Zou, *Local metaplectic
correspondence and applications*, Math. Z. 305 (2023), article 43,
pp. 16–17 of 33 (`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
The precise implication is internal to the Library.

It assumes `KPMetaplecticCorrespondenceStatement`,
`AllFieldBZ.SegmentHeadSquareIntegrableStatement` and
`KPHeadMaximalJacquetLiftStatement`. Its conclusion is the full
`KPCuspidalLiftExponentStatement`, including the lift of every real twist.

The choice of hypotheses comes from considering the two-term covering
segment with step the reducibility exponent $x$. The first two inputs
allow its essentially square-integrable head to be compared with a linear
segment head. The last input describes the ordered base classes of the
linear lifts of the two Jacquet factors. For the factors lifting to the
segments $\Delta_0$ twisted by $nx$ and $\Delta_0$, the predicted shift
between their bases is the length of $\Delta_0$. This gives a way to make
the cuspidal support comparison in Zou's argument using the maximal
Jacquet module. The real twist identity comes directly from the character
relation and the behavior of heads under twisting.
