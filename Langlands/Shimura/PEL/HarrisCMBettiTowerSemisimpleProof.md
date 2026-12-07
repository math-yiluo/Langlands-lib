# Semisimplicity of the complexified Betti tower of the Harris CM Shimura varieties

`cmHarrisComplexBettiTowerSemisimple` proves `CMHarrisComplexBettiTowerSemisimpleStatement D C ρ`
(module `HarrisCMBettiTowerSemisimpleStatement`) with exactly the hypotheses of that
proposition: `[IsCMField F]`, `[IsScalarTower E F A]`, `[IsScalarTower ℚ F A]` and
`[Module.Finite K W]`, together with the ambient datum
`D : CentralSimpleUnitaryData E F A (r + 1)`, the signature charts `C`, `[Module.Finite ℚ A]`
and the algebraic representation `ρ` of `D.rationalInvolution` base changed to `K` on `W`.

The theorem says: if every nonzero element of `A` is a unit, then for every algebra structure
of `ℂ` over `K`, every finite type `I` and every degree `i`, the representation of `GG(𝔸_f)`
(`D.rationalInvolution.FiniteAdelicPoints`) on the complexified Betti tower
`colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` (the colimit `towerAction` of
`cmHarrisComplexBettiLevelCohomology D C ρ I i` over the small levels) is semisimple
(`Representation.IsSemisimpleRepresentation`: its lattice of subrepresentations is
complemented).

## Proof

The proof is one term: the reduction `cmHarrisComplexBettiTowerSemisimple_of_matsushima`
(module `HarrisCMBettiTowerSemisimpleReduction`), which proves

`CMHarrisBettiTowerMatsushimaStatement D C ρ → CMHarrisAutomorphicCharacterSemisimpleStatement D C → CMHarrisComplexBettiTowerSemisimpleStatement D C ρ`,

applied to the two theorems

- `cmHarrisBettiTowerMatsushima D C ρ` (module `HarrisCMBettiTowerMatsushimaProof`), which proves
  Matsushima's formula for the tower, `CMHarrisBettiTowerMatsushimaStatement D C ρ`, and
- `cmHarrisAutomorphicCharacterSemisimple D C` (module
  `HarrisCMAutomorphicCharacterSemisimpleProof`), which proves
  `CMHarrisAutomorphicCharacterSemisimpleStatement D C`.

The reduction and `cmHarrisBettiTowerMatsushima` take the explicit arguments `D`, `C`, `ρ` and
the instance hypotheses of the target statement. `cmHarrisAutomorphicCharacterSemisimple` is
stated for a datum `D : CentralSimpleUnitaryData E F A n` of arbitrary rank `n` and its charts
`C` only, without `K`, `W` or `ρ`; of the target's four instance hypotheses it takes only
`[IsScalarTower E F A]`, and it does not take `[Module.Finite ℚ A]`. All three therefore apply to
the arguments of the target, and the term typechecks without further argument.

For orientation, the three ingredients say the following.

- `cmHarrisBettiTowerMatsushima`: for division data, the Betti tower representation is
  equivalent (`Representation.Equiv`) to the direct sum, over the pairs `(j, χ)` with `j ∈ I` and
  `χ` a character of the positive real scalars, of the action of `GG(𝔸_f)` on the relative Lie
  algebra cohomology `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`, where `𝒜_χ` is the space of automorphic
  forms of central character `χ` and `W_{χ⁻¹}` the coefficient vectors of central character
  `χ⁻¹`.
- `cmHarrisAutomorphicCharacterSemisimple`: for division data and every character `χ` of the
  positive real scalars, the representation of `GG(𝔸_f)` on `𝒜_χ` is semisimple.
- `cmHarrisComplexBettiTowerSemisimple_of_matsushima`: relative Lie algebra cohomology with
  coefficients in a semisimple representation tensored with a finite-dimensional one is again
  semisimple, because `𝔤_ℂ` and `W` are finite-dimensional, so the cocycles embed into a finite
  power of the coefficient representation and the cohomology is a quotient of them
  (`isSemisimpleRepresentation_automorphicCharacterCohomologyAction`, module
  `Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology`); and a representation
  equivalent to a direct sum of semisimple representations is semisimple
  (`complementedLattice_of_equiv_directSum`, module
  `Langlands.Representation.SemisimpleIntertwining`).

## Sources

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties* (2001), §III.2,
printed p. 103, use Matsushima's formula to describe the limit over levels of the cohomology of
these Shimura varieties as a direct sum of relative Lie algebra cohomology of automorphic
representations, from which its semisimplicity follows. Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, 2nd ed. (2000), Theorem VII.5.2,
prove Matsushima's formula for a cocompact discrete subgroup. The Lean proof adds no argument
of its own: it combines the reduction with its two inputs, as described above.
