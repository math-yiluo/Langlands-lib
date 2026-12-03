# Metric comparison in finite unramified descent

The complete invariant metric of the common upper building restricts to
the fixed locus of the coefficient automorphisms over the finite extension.
Each finite Galois automorphism lifts to an upper automorphism. Agreement
of the actions then makes the restricted metric invariant under the finite
action.

For any invariant metric realization over the finite extension, the same
construction pulls back distances along the descent embedding. In both
applications, `ValuationBuildingData.MetricRealization` records a complete
metric satisfying the nonpositive-curvature midpoint inequality, with
isometric rational-point actions and continuous orbit maps. The fixed locus
is closed and contains the unique midpoint of each pair of its points.
Equivariance transfers the rational-point isometries, and the open
stabilizers of Axiom 4.1.2 give continuous orbit maps. This proves
`HasTameMetricComparison` in the unramified case. [BuildingDescent](BuildingDescent.md#metrics)

In Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Theorem
12.9.2 (printed p. 464, PDF p. 495) identifies the reduced building with the
fixed locus as a metric space. For equivariant metrics that are Euclidean
on apartments, Remark 12.7.2 (printed p. 459, PDF p. 490) explains the
choice of a source metric making the fixed-point bijection an isometry.
