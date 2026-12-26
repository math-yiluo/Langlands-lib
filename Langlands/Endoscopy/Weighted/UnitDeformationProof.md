# The deformed sum of twisted unit integrals: proof

`unitDeformation : UnitDeformationStatement` proves the statement of
[UnitDeformation](UnitDeformation.md), from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–196.

The proof is `unitDeformation_of` from
[UnitDeformationReduction](UnitDeformationReduction.md), applied to two
proved statements:

- `outerFiberStatement : OuterFiberStatement` from
  [OuterFiberProof](OuterFiberProof.md). It is used with the ambient group,
  the intermediate group and the inner group in the universe of the field,
  as in `unitTerms`.
- The second component of `orbitAssembly : OrbitAssemblyStatement` from
  [OrbitAssemblyProof](OrbitAssemblyProof.md), which is
  `AssemblyLimitStatement`.

The first conjunct, `UnitIntegralComparisonStatement`, is
`unitIntegralComparison` and uses neither of them. The second,
`UnitSumStatement`, is `unitSum_of`. After reindexing, a family in
`unitTerms` is generically the integral of its orbit, and the outer descent
writes this integral generically as a combination of corrected orbital
integrals. Induction on the span for fixed coefficients and the assembly
limit then give `CompactValue` and convergence at the general position
limit. [UnitDeformationReduction](UnitDeformationReduction.md) gives the
details.
