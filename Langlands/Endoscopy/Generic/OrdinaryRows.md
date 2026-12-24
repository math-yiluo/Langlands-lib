# Ordinary orbital sums at every nonzero scale

`OrdinaryRowsStatement` is an ordinary group counterpart of the weighted chart comparison in `SignedTransferRowsStatement`. It provides classes satisfying `Tempered.OrbitTerm.GroupClass.InChartAt` for the group equations of `OrbitalNeighborhoods` and the ordinary scaled row evaluation used by `PrincipalRowTransferStatement`. Its normalization is the one in `Tempered.OrbitMatchingStatement`.

Let \(H\) be a Hausdorff, locally compact, σ-compact topological group with Borel Haar measure \(\nu\). It acts continuously on a finite-dimensional space \(X\) over a nonarchimedean local field \(F\), commuting with base-field scalars. A chart \(e\) is a `ConjugacyChart` if for every pair of points \(x,y\) in its source and every \(j\in H\),

\[
 j^{-1}e(x)j=e(y)\quad\Longleftrightarrow\quad j^{-1}\cdot x=y.
\]

Use a `TwistedTransferDatum` with identity twist, normalized against \(\nu\). `ordinarySum` is its sum of ordinary orbital integrals over the given representatives, with the supplied factors and quotient measures. Assume that for every chart point conjugate after applying \(e\) to any such representative, the corresponding Lie orbit is closed. The hypotheses permit arbitrary factors. Interpreting the sum as a stable orbital integral requires the appropriate stable classes and normalization.

For any degree \(d\), each scale \(t\in F^\times\) and index \(\gamma\) have a measured row \(R_{t,\gamma}\) on \(X\). Its terms correspond bijectively to the representative indices whose classes meet the chart. A term at \(x\) corresponds to a representative \(y\), with \(t^2x\) in the source. For every \(v\) with \(t^2v\) in the source, \(v\) belongs to the orbit of \(x\) exactly when \(e(t^2v)\) is conjugate to \(y\). The associated group class has point \(e(t^2x)\), weight the original factor at \(y\), and the same unweighted integral as at \(y\) on every group test. It satisfies `InChartAt`, including the relation between its weight and the Lie weight by the factor \(|t|^d\).

On group tests supported in the chart target the full `ordinarySum` is the row's `groupValue`. If \(\dim_F X=d+r\) and \(f\) represents `regularDilation d t φ` through the chart, the sum at every index is

\[
 |t|^{-2r} R_{t,\gamma}(\varphi).
\]

No choice of a contracting sequence or tests is needed for these conclusions.
