# Matrix coordinates and levels for principal descent

`PacketTable.GLComparison.MatrixRaysStatement` gives a sufficient
condition for `PrincipalData.RationalRays` in `AubertNormDescent`.
It treats the level and support choices in the normalized Jacquet
comparison in Xu, Appendix A, diagram (A.2) on p. 947, used in (A.1). This is an
internal combination of the rational chamber and compact translation
criteria.

`PrincipalCuts.MatrixPowers` describes subsets \(X_k\) of the local Levi
as the rational parts of matrix power chambers at scales \(\pi^k\).
It specifies a compatible Levi model, a nonempty finite family of
field embeddings, Galois descent, block weights, and the values of the
geometric matrices on rational points. In the ordinary case the values
come from the Levi element itself. In the twisted case they come from
its product with its twist. Accordingly, the projected scalar on a
block of weight \(w_j\) is \(\pi^{2w_j}\) for the ordinary argument
and the square of the projected scalar is \(\pi^{2w_j}\) for the
twisted argument.

`Ordinary.MatrixRay` uses the ordinary chart and a fixed block model
as in `OrdinaryRayStatement`. `CutLevi.MatrixRay` uses the comparison's
actual target identification, an involutive twist and the stability
conditions of `CutRayStatement`. Both require an assigned central
element with strictly ordered scalar valuations. In the twisted case
the scalar must be fixed by the twist.

`PrincipalData.MatrixRays` chooses this data for each stable cut and
each of its Weyl labels, independently of the tests. It also requires
`PinnedChambers` and the measured comparisons `CentralRay` for all
sufficiently large powers, with the same characters throughout.
The conclusion supplies levels with compact preimages for the actual
test functions, with `OnRay` at the prescribed depths in the sense of
`RationalRays`. The compact translation results give levels one test
at a time. `MatrixNormRayStatement` and `RationalChamberStatement`
allow their translated supports to be enlarged to the specified
chambers. The set of labels is finite and may be empty.

The matrix coordinates and the norm and measure comparisons are
hypotheses. This criterion does not construct them from a packet table.
