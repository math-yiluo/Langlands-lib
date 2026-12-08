# Proof of the reduction of adjacent holomorphy on the unitary axis

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentUnitaryHolomorphyReductionProof`.

The theorem `adjacentUnitaryHolomorphyReduction` proves
`AdjacentUnitaryHolomorphyReductionStatement` (module
`Archimedean.AdjacentUnitaryHolomorphyReduction`): for `F = ℝ` and `F = ℂ`, the adjoint relation
`AdjointStatement`, the cocycle relation `NormalizedCocycleStatement` and the existence of
presentations of the unnormalized operators `UnnormalizedPresentationExistence` imply
`AdjacentUnitaryHolomorphyStatement`.

## Proof

For each of `realParameterSystem` and `complexParameterSystem`, apply the rank-one theorem
`adjacentUnitaryHolomorphy_of` (module `Archimedean.AdjacentUnitaryRankOne`) with:

- the adjoint and cocycle relations for that system (the two components of `AdjointStatement`
  and `NormalizedCocycleStatement`);
- normalized presentations for every permutation, from `exists_realNormalizedPresentation` and
  `exists_complexNormalizedPresentation` (module `Archimedean.NormalizedPresentationExistence`)
  applied to the corresponding component of `UnnormalizedPresentationExistence`;
- entire `ε`-factors, `realPairEpsilon_differentiable` and `complexPairEpsilon_differentiable`;
- normalizing numerators that do not vanish identically, `exists_normalizingNumerator_ne_zero`
  with the regularity of the pair `L`-factors in the right half-plane
  (`realPairLFactorRightHalfPlaneRegularity`, `complexPairLFactorRightHalfPlaneRegularity`);
- invariant skew forms on unitarizable blocks: for these systems `S.IsUnitarizable b` is by
  definition the existence of an invariant positive form on the `(𝔤, K)`-module of `b` that is
  skew under the real Lie algebra (`IsRealUnitarizableGKModule`,
  `IsComplexUnitarizableGKModule`).

## Origin

The reduction follows J. Arthur, *Intertwining operators and residues I. Weighted characters*,
J. Funct. Anal. 84 (1989), Theorem 2.1, printed pp. 28–29, and the remark on printed p. 50, for
the normalization of C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
ÉNS (4) 22 (1989), §I.1, printed pp. 607–608; see the Markdown of the statement module.
