# Codimension of a nonempty root valuation stratum

`rootCodimension` proves [`RootCodimensionStatement`](RootCodimension.md)
by computing the index on each arc and the codimension at each sufficiently
high jet level.

Write $\ell=\operatorname{ord}(w)$, $e=\texttt{stratumIndex}\ k\ P\ w\ m$
and $c$ for the conductor of the action of $w$ on the Cartan. For any arc
$a$ of the stratum, let $d(a)$ be its discriminant order. The exact index
identity in [`stratumIndex_spec`](StratumIndexProof.md) and the evaluation in
[`stratumDiscriminant`](StratumDiscriminantProof.md) give
$$
\ell(2e)=\sum_i m_i+\ell c=\ell(d(a)+c).
$$
The finite Weyl group gives $\ell>0$, so cancellation yields $2e=d(a)+c$.

At any $N>2e$, [`stratumClosed`](StratumClosedProof.md) gives a locally
closed realization of the stratum by `jetStratum` at level $N$.
[`stratumJets`](StratumJetsProof.md) gives irreducibility of that same
locus and computes its scheme codimension as the linear cost at length
$\ell N$ plus $e$. Since $N$ is positive, the first conclusion of
[`AffineJet.levelIndependence`](../../AlgebraicGeometry/AffineArcLevelIndependence.md)
identifies the arc codimension with this scheme codimension.
