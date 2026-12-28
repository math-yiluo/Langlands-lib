# From the refined terms to the invariant distribution

`DescentComparisonStatement` gives a conditional comparison at one stable
parameter \(X\). The conclusions are the proposition in VII.5.1 for every
normalized pair over \(X\) and the corresponding equality of distributions
in VII.3.3. The right hand side uses `Parameters.expansion`, including
its principal term in the quasi-split inner case.

For each pair and test, `Data` puts the sum of VII.5.9(2) and the
calculation of VII.8 in the same coordinates. It requires the same
normalized pair and chamber system, the same local profiles, and one
projection of the admissible triples to the descended data. The rational
coefficient formula refers to the original input and test.

`Geometry` specifies the fibres of rational conjugacy classes and their
level comparison, support and centralizer data. Orbit finiteness and the
representative condition are required only for a realized parameter.
`Evaluations` begins with the individual comparison on p. 832. It uses
the first transfer average and volume ratio, the transfer comparisons
with the simply connected covers, ordinary stabilization at the identity
for those covers, the covering distribution identity and the evaluation
of the invariant coefficient on each represented class. In particular
ordinary stabilization at the identity occurs explicitly in `Z.Matches`.

These geometric and arithmetic premises, the finiteness of the eligible
classes, the torus data, local constancy of the Weyl actions and the named
intermediate statements are hypotheses. The result does not establish
their existence for general number-field triplets or discharge the
simultaneous induction of VII.3.

The comparison follows Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.5.1–5.3, pp. 812–818, VII.5.9,
pp. 832–833 and VII.8.1–8.4, pp. 916–922.
