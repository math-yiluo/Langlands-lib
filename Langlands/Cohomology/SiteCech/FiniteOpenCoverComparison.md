# Ordinary cohomology from the Čech complex of a finite open cover

`Langlands.Cohomology.SiteCech.FiniteOpenCoverComparison` concerns a finite open
cover `U : Fin k → Opens X` of a topological space and its Čech cochain functor
`finiteOpenCoverCochains U hU R` on sheaves of `R`-modules
(`Langlands.Cohomology.SiteCech.FiniteOpenCoverTerms`). Its degree `n` term is the
product of the sections over the intersections `U (α 0) ∩ … ∩ U (α n)` of the
ordered tuples `α`. A coefficient sheaf is good for the cover when every term
functor has vanishing higher right derived functors on it
(`ComplexDerivedComparison.TermAcyclic`).

## Main declarations

- `termAcyclic_of_openIntersections F hF`: if the higher right derived functors
  of evaluation on every tuple intersection
  (`OpenDerivedEvaluation.evaluation`) vanish on `F`, then `F` is good for the
  cover.
- `finiteOpenCoverCohomologyIso n`: on good coefficient sheaves, the `n`-th
  cohomology of the Čech complex is naturally isomorphic to the ordinary sheaf
  cohomology `TopologicalDerivedSections.ordinaryCohomology X R n`.
- `vertexStarIntersection_properties T n α hv`: for a finite triangulation `T`
  of a Hausdorff space, every nonempty intersection of vertex open stars is
  contractible, strongly locally contractible and paracompact.
- `termAcyclic_vertexStars_of_isZero T hT F hF`: a sheaf is good for the
  vertex-star cover of `T` when its restriction to every nonempty tuple
  intersection has no higher ordinary cohomology.
- `termAcyclic_vertexStars T hT vanishing F hF`: given
  `ContractibleConstantSheafAcyclicityStatement` (the hypothesis `vanishing`),
  a sheaf is good for the vertex-star cover when its restriction to every
  nonempty tuple intersection is isomorphic to a constant sheaf.

## Proof

The degree `n` term functor is the limit, over the finite discrete set of
tuples, of the evaluations on the tuple intersections; this description is
natural in the sheaf. Finite products of modules are exact, so the right derived
functors of the term are the products of the right derived evaluations
(`DerivedComparison.rightDerivedCompIso`), which gives
`termAcyclic_of_openIntersections`.

The Čech nerve of the cover is locally surjective onto the terminal sheaf, so the
free Čech augmentation is a quasi-isomorphism. On good coefficients the Library
comparison `cohomologyIsoDerivedTargetHom`
(`Langlands.Cohomology.SiteCech.CohomologyComparison`) identifies Čech
cohomology with the derived functors of sections over the top open, and
`freeRepresentableSectionsDerivedIso` identifies these with ordinary cohomology.

A nonempty intersection of vertex open stars of a finite triangulation is
contractible (`contractibleSpace_openTupleIntersection_vertexStars`). It is
strongly locally contractible as an open subspace of a finitely triangulated
space (`Langlands.Topology.FiniteSimplicialLocalContractibility`). It is
paracompact because the space is metrizable, being homeomorphic to a finite
geometric realization. The derived evaluation on an open is the ordinary
cohomology of the restriction (`OpenDerivedEvaluation.rightDerivedEvaluationIso`).
On an empty intersection every sheaf has no stalks and is therefore zero; a zero
object is injective, so its higher cohomology vanishes.
