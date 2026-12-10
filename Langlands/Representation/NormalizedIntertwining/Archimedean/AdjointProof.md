# Adjoint of the archimedean normalized intertwining operators

This module concerns `Langlands.NormalizedIntertwining.Archimedean.AdjointStatement` (module
`Archimedean.Adjoint`), property (4) of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. ÉNS (4) 22 (1989), §I.1, p. 607, with the remark on p. 608, for `F = ℝ` and
`F = ℂ`. For irreducible admissible blocks with invariant positive Hermitian forms, the
adjoint of the normalized operator `N(σ, π, s)` for the Hermitian pairing of the compact
pictures is `N(σ⁻¹, σπ, -σs̄)` at every parameter where both operators are regular.

## Proof

The theorem `adjoint` proves `AdjointStatement` in one step: it applies `adjointReduction`
(module `Archimedean.AdjointReductionProof`), the proof of `AdjointReductionStatement`
(module `Archimedean.AdjointInputs`), to its two inputs.

- `unnormalizedAdjoint` (module `Archimedean.UnnormalizedAdjointProof`) proves
  `UnnormalizedAdjointStatement`: the adjoint property of the unnormalized intertwining
  integrals on a cone of convergence.
- `unitaryPairFactorConjugation` (module `Archimedean.UnitaryPairFactorConjugationProof`)
  proves `UnitaryPairFactorConjugationStatement`: the conjugation of the Rankin–Selberg
  factors of pairs of unitarizable blocks.

The account of the reduction, which shows that the normalizing factors of the two sides are
complex conjugate up to a sign and extends the identity from the cone of convergence to every
regular parameter by holomorphy, is on the page of
`Archimedean.AdjointReductionProof`; the accounts of the two inputs are on the pages of their
modules.
