# Holomorphy of archimedean normalized operators at unitary inversion differences: proof

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyProof`.

## Main statement

The theorem `Langlands.NormalizedIntertwining.Archimedean.unitaryInversionHolomorphy` proves
`UnitaryInversionHolomorphyStatement` (module
`Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphy`):
for `F = ℝ` and `F = ℂ`, every `a ∈ Fˣ`, every block shape `B` of `N`, every family
`π_1, …, π_m` of irreducible admissible unitarizable blocks, every `σ ∈ S_m` and every
`s ∈ ℂ^m` with `Re(s_i - s_j) = 0` for all inversions `(i, j)` of `σ`, the normalized operator
`N(σ, π, ·)` for the additive character `ψ_a` is holomorphic at `s`: some normalized
presentation of it has a denominator that does not vanish at `s`. This is the first assertion
of Mœglin–Waldspurger (1989), §I.1, property (3), for `GL_N(ℝ)` and `GL_N(ℂ)`.

## Proof

The theorem combines two reductions with three proved inputs.

- The inputs: `adjoint` (module `Archimedean.AdjointProof`) proves the adjoint relation
  `AdjointStatement`; `normalizedCocycle` (module `Archimedean.NormalizedCocycleProof`) proves the cocycle relation
  `NormalizedCocycleStatement`; `unnormalizedPresentationExistence` (module
  `Archimedean.UnnormalizedExistenceProof`) proves the existence of presentations of the
  unnormalized operators, `UnnormalizedPresentationExistence`.
- `adjacentUnitaryHolomorphyReduction` (module `Archimedean.AdjacentUnitaryHolomorphyReductionProof`)
  turns these three inputs into `AdjacentUnitaryHolomorphyStatement`: holomorphy of the
  normalized operator of an adjacent transposition of unitarizable blocks on the unitary axis.
- `unitaryInversionHolomorphyReduction` (module
  `Archimedean.UnitaryInversionHolomorphyReductionProof`) turns the cocycle relation, the
  existence of presentations and `AdjacentUnitaryHolomorphyStatement` into
  `UnitaryInversionHolomorphyStatement`, by induction on the number of inversions of `σ`
  through adjacent descents.

The Markdown pages of the two reduction modules describe their proofs; the rank-one argument
follows Arthur (1989), Theorem 2.1, as Mœglin–Waldspurger cite it on printed p. 608.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, property (3), printed pp. 607–608.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), 19–84, Theorem 2.1.
