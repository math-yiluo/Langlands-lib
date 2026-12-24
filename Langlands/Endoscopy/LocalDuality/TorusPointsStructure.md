# Maximal tori on points over a separable closure

`Langlands.Endoscopy.LocalDuality.torusPointsStructure` proves
`TorusPointsStructureStatement`, the geometric structure used in the
normalizer argument of Serre, *Galois Cohomology*, III.4.3, proof of
Theorem 4.

The proof applies `torusPointsStructureSplit` to four geometric results.
`maximalTorusPointsConjugacy` supplies containment and conjugacy in the
identity component. `cartanPointsDecomposition` supplies the commuting
nilpotent factor with bijective positive power maps. `torusWeylPointsFinite`
gives finite index of the centralizer in the normalizer.
`torusRationalPointsDivisible` supplies divisibility and finiteness of each
positive torsion subgroup. The reduction transports these facts from the
base change to coefficient points and incorporates the finite component
quotient in the index assertion.
