# The pinned central ray under a field involution

This is an internal matrix calculation for the twisted GL comparison in AGIKMS, §5.4, Theorem 5.4.1. It extends the criterion `TwistedAubert.PinnedRayStatement` for the inverse-transpose twist to its composite with a field involution. The ordinary criterion is a hypothesis.

For a reflection-stable cut with block shape \(A\), choose \(\pi\in E^\times\) fixed by the involution and of valuation less than one in multiplicative notation. Use the scalar
\[
 c_i=\pi^{\operatorname{length}(A)-1-2i}
\]
on block \(i\), numbering from zero. The entrywise field action preserves the equations defining the opposite radical. It preserves principal levels by the action on the valuation ring and powers of its maximal ideal in positive rank, and by triviality in rank zero. Applying the involution twice proves the reverse inclusion. The entries of the diagonal matrix with blocks \(c_i\) are fixed since the field involution fixes \(\pi\). Thus `PrincipalCuts.fieldRay` obtains stability of both subgroups, the fixed scalar formula and strict ordering of the valuations from the ordinary criterion.

`ParameterCharts.Pinned.central` pulls this scalar back along the chosen normalized Levi chart. Commutation in the block Levi proves centrality. `Pinned.matrixRay` uses the module topology of the tower of p-adic fields, the pinned twist formula and the target involution. Given the ordinary criterion and the matrix powers in the source orbit model of the chart, it proves the twisted `CutLevi.MatrixRay` condition with exactly this central element. The ordinary Levi rays, comparison of chambers and central motion across the norm correspondence are separate conditions.
