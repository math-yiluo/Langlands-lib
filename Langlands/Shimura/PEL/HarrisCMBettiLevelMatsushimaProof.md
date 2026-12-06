# Matsushima's formula at each small Harris CM level

`cmHarrisBettiLevelMatsushima` proves `CMHarrisBettiLevelMatsushimaStatement D C ρ` with
exactly the hypotheses of that proposition: `[IsCMField F]`, `[IsScalarTower E F A]`,
`[IsScalarTower ℚ F A]` and `[Module.Finite K W]`, together with the ambient datum
`D : CentralSimpleUnitaryData E F A (r + 1)` and `[Module.Finite ℚ A]`. For division data,
every embedding `K → ℂ` and every degree `i`, it gives an isomorphism of presheaves on the
small CM levels from the complexified Betti cohomology `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), 𝒲)` to
`U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, the sum over the characters `χ` of the
positive real scalars.

## Proof

The proof is a single application of `cmHarrisBettiLevelMatsushima_of_comparisons`
(module `HarrisCMBettiLevelMatsushimaReduction`). That theorem derives the statement from
two comparisons, and the proof supplies each of them from the Library:

- `cmHarrisBettiSmoothLevel` (module `HarrisCMBettiSmoothLevelProof`) proves
  `CMHarrisBettiSmoothLevelStatement D C ρ`. It is the de Rham comparison: a natural
  isomorphism from complexified Betti cohomology on small levels to the relative cohomology
  of smooth rationally invariant functions fixed by the ordinary compact open level.
- `cmHarrisAutomorphicSmoothLevel` (module `HarrisCMAutomorphicSmoothLevelProof`) proves
  `CMHarrisAutomorphicSmoothLevelStatement D C ρ`. For every character `χ` of the positive
  real scalars, every compact open level and every degree, the inclusion of automorphic forms
  of central character `χ` into smooth functions induces a bijection on relative cohomology.

The reduction splits the smooth relative cohomology into the direct sum, over the characters
`χ`, of the cohomology of the `χ`-isotypic part twisted by `χ⁻¹`, compares each summand with
the automorphic one by the second input, and composes the result with the first input.

## Sources

This follows the route described in `HarrisCMBettiLevelMatsushimaStatement.md`:
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, 2nd ed. (2000), Corollary VII.2.7 and Theorem VII.5.2 (printed pp. 142 and 148), and
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.2,
printed p. 103. The Lean proof contains no analytic argument of its own: it combines the two
comparison theorems above through the published reduction.
