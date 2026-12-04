# Semisimplicity of the Harris CM Betti tower from Matsushima's formula

The module `Langlands.Shimura.PEL.HarrisCMBettiTowerSemisimpleReduction` proves
`cmHarrisComplexBettiTowerSemisimple_of_matsushima`: for the data of
`HarrisCMBettiTowerSemisimpleStatement`,

- Matsushima's formula for the tower, `CMHarrisBettiTowerMatsushimaStatement D C ρ`
  (module `HarrisCMBettiTowerMatsushimaStatement`), and
- the semisimplicity of the automorphic forms of each positive real central character,
  `CMHarrisAutomorphicCharacterSemisimpleStatement D C` (module
  `HarrisCMAutomorphicCharacterSemisimpleStatement`),

imply `CMHarrisComplexBettiTowerSemisimpleStatement D C ρ`.

## Proof

Assume that every nonzero element of `A` is a unit; this is `D.IsDivision` by definition. Fix
an algebra structure of `ℂ` over `K`, a finite type `I` and a degree `i`. Matsushima's formula
gives an equivalence `e` between the Betti tower representation and the direct sum, over the
pairs `p = (j, χ)` in `I × (positiveRealScalars →* ℂˣ)`, of the representations
`automorphicCharacterCohomologyAction` of `GG(𝔸_f)` on `H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})`.

Each summand is semisimple: the action on `𝒜_χ` is semisimple by the second hypothesis, and
`isSemisimpleRepresentation_automorphicCharacterCohomologyAction` (module
`Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology`) passes this to the
relative cohomology, using that `𝔤_ℂ` and `W` are finite-dimensional. A representation
equivalent to a direct sum of semisimple representations is semisimple
(`complementedLattice_of_equiv_directSum` in `Langlands.Representation.SemisimpleIntertwining`),
so the Betti tower representation is semisimple.
