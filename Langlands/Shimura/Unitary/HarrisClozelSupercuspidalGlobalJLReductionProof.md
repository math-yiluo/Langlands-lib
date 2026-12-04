# Global Jacquet–Langlands for a central division algebra: assembly from three inputs

This module proves two theorems from the same three hypotheses, and the implication
that the second gives:

- `GroupSchemeL2RestrictedTraceFactorizationStatement`;
- `DivisionAlgebraHeckeClassFinitenessStatement`;
- `JacquetLanglandsCharZeroStatement`.

`divisionAlgebraSupercuspidalGlobalTransfer_of_remaining` is the general transfer
`HasGlobalTransfer`. It applies to a central division algebra of dimension `(r + 1)²`
over a number field with compact additive adelic quotient. The algebra is division at
two finite places `v ≠ w` and split at every other finite place and at the infinite
places. The cuspidal realization is trivial on the split centre. Its local components
are irreducible, square-integrable at `v` and `w` and supercuspidal at `v`. The proof
applies `divisionAlgebraSupercuspidalGlobalTransfer_of_prerequisites` (module
`Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransfer`).

`harrisClozelSupercuspidalGlobalJL_of_remaining` derives
`HarrisClozelSupercuspidalGlobalJLStatement`. The proof applies
`harrisClozelSupercuspidalGlobalJL_of_prerequisites` (module
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReduction`), the
specialization of the general theorem to the Harris division datum.

`harrisClozelSupercuspidalGlobalJLReduction` proves
`HarrisClozelSupercuspidalGlobalJLReductionStatement` (module
`Langlands.Shimura.Unitary.HarrisClozelSupercuspidalGlobalJLReductionStatement`), the
implication from the three hypotheses to `HarrisClozelSupercuspidalGlobalJLStatement`. It
is `harrisClozelSupercuspidalGlobalJL_of_remaining` read as that implication.

In the first two proofs the three hypotheses fill the matching premises. The theorems below
fill the other premises.

- **Product trace comparison on the cuspidal range.**
  `divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites`
  is applied to the tensor comparison
  `divisionAlgebraCuspidalSimpleTraceComparison` and to the test regularity
  `divisionAlgebraRestrictedTestRegularity`.
- **Compact quotient.** `divisionAlgebraUnitsCompactQuotient`.
- **Hilbert sum decomposition.** `groupSchemeCompactQuotientL2Decomposition`.
- **Archimedean trace class.** `archimedeanUnitaryTraceClass`.
- **Archimedean character separation.**
  `archimedeanUnitaryCharacterSeparation_of_traceClass`, applied twice to
  `archimedeanUnitaryTraceClass`.
- **Hecke isolation of discrete cuspidal summands.**
  `DiscreteHeckeIsolation.generalLinearDiscreteCuspidalHeckeIsolation`.
- **Matching trace.** `jacquetLanglandsMatchingTrace`.
- **Local matching of supercuspidal coefficients.**
  `supercuspidalCoefficientDivisionMatching`.

The proofs use nothing beyond these theorems and the three hypotheses. The
existence statement is that of Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)* (1991), §3.1, Théorème 3.3(i),
p. 108, which Clozel attributes to Vignéras and to Arthur–Clozel (Theorem B). The
proof does not follow those sources. It compares simple trace formulas for the matrix
group and for the unit group of the division algebra, with test functions that have a
supercuspidal matrix coefficient at one division place and regular elliptic support at
the other.
