# Realization of ordinary unit germs from orbit charts and signed bases

The module `Langlands.Endoscopy.Weighted.UnitRealizationProof` proves
`unitRealization : UnitRealizationStatement.{u,v,r,s,e,m}`, the statement of
[UnitRealization](UnitRealization.md): compact values, avoidance of inverses by
restricted characters, the orbit chart criterion and the reconstruction of
ordinary unit germs.

The proof is the application of `unitRealization_of` from
[UnitRealizationReduction](UnitRealizationReduction.md) to the following
theorems, which prove its seven hypotheses.

| Hypothesis of `unitRealization_of` | Theorem | Module |
| --- | --- | --- |
| `CompactTermsStatement.{r,m}` | `compactTermsReduction` | [LocalDeformationReduction](LocalDeformationReduction.md) |
| `SplitRadiusStatement.{r}` | `splitRadius` | [LocalDeformationReduction](LocalDeformationReduction.md) |
| `LogChartEstimateStatement.{r}` | second conjunct of `logCharts` | [LogChartsProof](LogChartsProof.md) |
| `SignedBasisStatement.{e,r}` | `BasisRestriction.signedBasis` | [BasisRestrictionProof](BasisRestrictionProof.md) |
| `RestrictionStatement.{0,e,r}` | `BasisRestriction.restriction` | [BasisRestrictionProof](BasisRestrictionProof.md) |
| `OrbitRowStatement.{u,v,0,e}` | `orbitRow` | [ParabolicFacesProof](ParabolicFacesProof.md) |
| `InducedDescentStatement.{u,v,r,s,e}` | fourth conjunct of `unitSpecialization` | [UnitSpecializationProof](UnitSpecializationProof.md) |

The universe levels `0` come from the Levi index type `W.diagram.Ambient` of a
`LeviDiagram`, which lies in `Type`. For `logCharts.{0,0,r}` the first two
levels are irrelevant: they only concern the third conjunct
`ChartRealizationStatement`, which is not used.

## Outline of the argument

The page [UnitRealizationReduction](UnitRealizationReduction.md) describes the
steps in detail.

1. **Compact values.** A compact expression agrees near one with a finite
   combination of chart values of the same degree (`CompactTermsStatement`).
   The chart estimate gives one positive exponent for all of them, hence for the
   combination. The comparison of the split radius with the coordinate radius
   (`SplitRadiusStatement`) changes the exponent. This gives the limit in
   general position and the power bound of `CompactValueStatement`.
2. **Restricted avoidance.** A character equal to a root of the smaller center
   along the map of tori takes values different from $1$ in general position
   and from $-1$ near one, hence different from its inverse.
3. **Orbit charts.** The signed basis formulas on both centers and their
   restriction identify the induced coefficient with the basis sum of the second
   center. Descent of orbital rows, restricted avoidance and compact values then
   give the specialization criterion `FlatData.Specializes`.
4. **Unit germs.** Compact values give the generic limits, the estimate and the
   compact reduction. Specialization and `InducedDescentStatement` give
   `Descends`. The ordinary shift recursion of `weightedShift` gives the
   expansion of every distribution of the geometric span.

## Relation to the source

The statement page [UnitRealization](UnitRealization.md) locates the
corresponding arguments in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, II.1.5, II.1.7, II.3.2 and II.4.1, and its
intended use in II.4.7. The Lean proof follows the reduction above and uses no
property of specific groups beyond the hypotheses of the statement.
