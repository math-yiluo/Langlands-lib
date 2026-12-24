# A common scalar for the linear and covering adelic tensors

Let $C$ be trace cover data in rank $r+1$ over a totally complex number field and let $q=n/\mathrm{kpCenterDegree}(r+1,n,c)$. Fix Haar measures $m,p$ on the local centres and $\alpha,\nu,\rho$ on the positive real split factor, the determinant norm one centre and the centre of the covering split quotient, respectively. Use the Borel structures of the declaration and assume right invariance of $\alpha$.

`CommonTensorStatement` assumes `ProjectedMeasures` for $m,p$ and `ProjectedSplitCentres` for $\alpha,\nu,\rho$. The latter says that for every continuous real function on adelic linear GL the integral after the $q$-power map on the linear centre with its split measure equals the integral after projection from the covering centre with its split measure.

Under these hypotheses there is a single nonzero complex scalar $b$ for both tensor tests. For every compatible pair of central characters with the linear character trivial on the indicated positive real ideles, there is a quotient character giving `RealizesRestrictedTensor` with scalars $b,b$. In particular the two central averages factor simultaneously with the prescribed local measures and the actual local restrictions of the characters.

## Proof

`integrated_projection` translates the local measure identities to equalities of integrals. The central power maps are proper by `kpTraceCentrePowerProper` and its local counterpart. Projection is proper by the finite kernel and local homeomorphism properties, and the centres are closed. Passing to restricted product coordinates turns `ProjectedSplitCentres` into the required global equality there. The power criterion for integral central elements gives unit mass on the preimage of the linear level cofinitely.

`kpTracePairedReference` now provides normalized references with a common nonzero integral. The linear and covering specializations in `KPTraceReferenceTensor` factor the central averages with this normalization. The compatible character descends to the covering quotient. The linear and covering restriction identities identify the characters used by the product formulas, and `kpTraceFactoredPair.of_centerAverage` combines them. The split test and coefficient transformation lemmas provide continuity, compact support and the anti-genuine transformation law.
