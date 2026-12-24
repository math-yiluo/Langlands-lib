# Principal comparison with a common measured norm datum

`GLComparison.PrincipalGeometry` records a geometric realization at the
two packet keys. It uses one scheme model for twisted GL, one system of
orbital measures and compatible factors, and the ordinary chart at the
new key. The Haar normalization is shared. The ordinary chart at the
original key is obtained by transport. The conditions on tests are the
two `UsesMatchingData` equivalences and `RationalRays` for the cuts with
the ordinary charts of the zero endoscopic label. The ordinary ambient
group and the ordinary standard Levis have reductive rational models.

The definition allows specified centralizer measures. For example, taking
the measures from `OrbitalMeasures.choose` gives `SchemeModel.chart`,
and taking them from `OrbitalMeasures.ofHaar` gives `chartOfHaar`.
Compatibility with the norm datum and the matching predicates is required
for the particular measures used.

`PrincipalGeometry.spec` uses `MatchingData.ofFactors` for convergence
and rational representatives. The matrix chart supplies involutivity
and both orbit charts on the GL side. `RationalPresentation.ofCharts`
gives a presentation of the saturated rows, and `chambers_of_norm`
provides the chamber conditions for those very rows.
`LocalSystem.principal_of_geometry` applies `principal_of_base` to this
presentation and the given packet induction model and source character
relation. The norm and factor statements and the steps of principal
descent are hypotheses. This result does not construct the geometric
realization for an arbitrary packet system.
