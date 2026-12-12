# Fréchet continuation for one compact-finite section

`isKPFrechetMeromorphic_of_compactFiniteSection` proves
`KPCoverFrechetContinuationSingleSectionStatement`. Fix the restricted-product cover,
rational splitting, characters and exponent of `KPCoverFrechetContinuationKFiniteStatement`.
Choose one section in `kpEisensteinSections` whose right translates under the covered
archimedean standard compact subgroup span a finite-dimensional space.

Suppose a family $\Phi(\nu)$ agrees with the defining Eisenstein series of this section
in the dominant chamber for every flat extension, and for each $g$ the scalar function
$\nu\mapsto\Phi(\nu)(g)$ is meromorphic with the same domain of holomorphy $U$.
Both assumptions concern only the chosen section. In particular this applies when a
continuation is given on a space of compact-finite sections.

For every closed matrix embedding of positive size and every smooth structure and
differential calculus as specified in the statement, the conclusion is
`IsKPFrechetMeromorphic` with the auxiliary predicate constantly true. Near each
parameter one obtains a meromorphic representative in a single Fréchet space of
functions of uniform moderate growth with a fixed growth exponent and finite level.
On the representative's open dense domain in that neighbourhood its values as
functions on the cover agree with $\Phi$. The neighbourhood, exponent and level
can depend on the section and the parameter.

## Proof

The proof uses the comparison of `kpCoverFrechetContinuationKFiniteReduction` for the
chosen section alone. `isCoverAutomorphicFunctionOn_kpArchimedeanFiniteEisensteinSections`
provides the automorphic input for `coverEisensteinMeromorphicContinuation` on the
covered standard Borel. Pulling back along `kpBorelParameterEquiv` gives a family in
diagonal coordinates with the required local Fréchet representatives.

Continuous evaluations on each local space give common local scalar meromorphic data.
`exists_isMeromorphicOn_of_local` glues these data to give a single domain for the
comparison family. Its agreement with the series far enough in the chamber follows from
`isKPEisensteinContinuation_iff_character`. The given chamber identity supplies the
corresponding agreement for $\Phi$. By `IsKPEisensteinContinuation.eqOn` the families
coincide on the intersection of their domains, which is open and dense.
`IsKPFrechetMeromorphic.congrOn` transfers the local representatives to $\Phi$.
