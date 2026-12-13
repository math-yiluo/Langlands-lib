# Regularity of Harish-Chandra’s invariant integral in split rank at most one

`invariantIntegralRegularityRankOne` proves `InvariantIntegralRegularityRankOneStatement`.
The [orbital and compact Cartan estimates](InvariantIntegralAnalyticInputs.md) give
integrability of the regular orbital weight on each group and the compact Cartan
bounds for a single Schwartz function and for smooth families. The orbital weight
controls absolute convergence at regular elements. For a general Cartan, the constant
term provides the family on the Levi subgroup. `constantTermContinuity` bounds
its seminorms, and `invariantIntegralLeviReduction` identifies the invariant integral
with the corresponding Levi expression. `invariantIntegralRegularityRankOneReduction`
combines these facts with the transformation laws on the cover, giving all clauses
of the statement, including the weighted derivative bounds and compact support for
compactly supported tests.

The descent follows Wallach, *Real Reductive Groups I* (1988), §§7.4.8–10,
printed pp. 247–250. For the transformation laws see Bouaziz, *Intégrales orbitales
sur les groupes de Lie réductifs* (1994), §3.2, printed pp. 579–580.
