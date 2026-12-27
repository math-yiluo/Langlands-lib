# Split Whittaker comparison from Levi symmetry

This is a conditional application of the split calculation to the two functional equations of AGIKMS v3, Theorem 1.8.1, using §§1.7, 2.1–2.3 and 2.6. The split presentation supplies rank-one charts, the analytic tests for the intertwining integrals, compatible cells and the other hypotheses in [ArchimedeanSplitApplication](ArchimedeanSplitApplication.md). The compact coordinate comparison follows from those charts and a symmetry of the inducing representation.

`LeviSymmetry` has two cases. For a compact representative $a$ of a self-lift take $\delta(m)=a^{-1}ma$. For a lift $j$ to a possibly different pair, take an `InverseTwist` $\tau$ into that pair and $\delta(m)=j^{-1}\tau(m)j$, writing $j$ also for its representative. In each case a `LeviReturn` supplies a continuous linear equivalence $A$ on the full inducing space satisfying
\[
 A\pi(n)=\pi(m)A \quad\text{if } n=\delta(m) \text{ and } m,n\text{ belong to the Levi},
 \qquad \ell A=\ell.
\]
This is the representation-theoretic input. The definition has no spectral or chart variables.

`LeviSymmetry.compactReturn` uses [ArchimedeanChartCoordinates](ArchimedeanChartCoordinates.md). In the ordinary case conjugation is an embedding, its restriction to the zero Levi is the lift's Levi map and it acts on ray exponentials by `WeylLift.rayExp_image`. For the twisted case the units formula gives $\tau^2=1$ by injectivity of the ambient representation. Continuity therefore makes $\tau$ an embedding as well. Compose its action on ray exponentials with conjugation by the inverse target representative. Both maps on directions commute with negation, and the root bijections put the positive source directions in the target arrangement expressed on the common split space. `SplitWalls.match_coordinates` gives all the required compact comparisons, including the possibility of inverting a complex circle.

`stable_of_symmetry` now applies the split scalar action and [ArchimedeanCompactApplication](ArchimedeanCompactApplication.md) to get parameter stability and equality of the graded local factors. For an `InducingDatum` at $t$, `comparison_of_symmetry` gives the integral comparison with scalar one, assuming `CuspidalJacquetExistence` and equality of the measure scale $q$ and the complex constant $k$ on every crossed direction. The family `p.family k j` satisfies the required integral normalization by `p.byIntegral`.

For any family $N$ with this normalization and the indicated entire Jacquet families, `whittaker_of_symmetry` gives the equality of the target functional after $N(t)$ with the source functional. `exceptional_of_symmetry` uses a carrying lift $\varepsilon$ in the source chamber and the Jacquet family there. Its right hand side uses that functional after $L(\varepsilon)$ on the source. The inverse twist in the inducing symmetry and this exceptional translation have separate roles. These results leave the split presentation, the inducing symmetry, the Jacquet existence input and the normalization of measures to the application.
