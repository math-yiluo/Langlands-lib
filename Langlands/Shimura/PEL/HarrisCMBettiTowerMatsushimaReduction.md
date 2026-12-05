# Matsushima's formula for the Betti tower from Matsushima's formula at each level

The module `Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaReduction` proves, in the namespace
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel`,

  `cmHarrisBettiTowerMatsushimaStatement_of_level :
    CMHarrisBettiLevelMatsushimaStatement D C ρ → CMHarrisBettiTowerMatsushimaStatement D C ρ`.

Both statements concern Harris's CM unitary data `D` of rank `r + 1` with signature charts `C`
and an algebraic representation `ρ` of the similitude group on a finite-dimensional `K`-vector
space `W`, and assume that `A` is a division algebra.

- `CMHarrisBettiLevelMatsushimaStatement` (module
  `Langlands.Shimura.PEL.HarrisCMBettiLevelMatsushimaStatement`) is Matsushima's formula at each
  small level: the presheaf `U ↦ ℂ ⊗_K H^i(Sh_U(ℂ), W)` on the small CM levels is isomorphic to
  `U ↦ ⨁_χ H^i(𝔤_ℂ, K∞; 𝒜_χ^{K_U} ⊗ W_{χ⁻¹})`, where `χ` runs over the characters of the
  positive real scalars, `𝒜_χ` is the space of automorphic forms of central character `χ`,
  `W_{χ⁻¹}` the coefficient vectors of central character `χ⁻¹`, and `K_U` the ordinary level
  `cmHarrisInverseOppositeLevel D U`.
- `CMHarrisBettiTowerMatsushimaStatement` (module
  `Langlands.Shimura.PEL.HarrisCMBettiTowerMatsushimaStatement`) is Matsushima's formula for the
  complexified Betti tower (Harris–Taylor 2001, §III.2, printed p. 103; Borel–Wallach,
  Theorem VII.5.2): for every finite type `I` and degree `i`, the tower
  `colim_U ℂ ⊗_K (I → H^i(Sh_U(ℂ), W))` is isomorphic, as a representation of `GG(𝔸_f)`, to
  `⨁_{(j, χ) ∈ I × X} H^i(𝔤_ℂ, K∞; 𝒜_χ ⊗ W_{χ⁻¹})` with the action
  `automorphicCharacterCohomologyAction` on the summand `(j, χ)`.

## Smoothness of the automorphic forms

`isSmooth_cmHarrisAutomorphicCharacterFiniteAction`: the action of `GG(𝔸_f)` by right
translation on the automorphic forms of central character `χ` is smooth. By
`mem_smoothAutomorphicForms_iff`, the smooth function underlying an automorphic form
(`automorphicToSmooth`) satisfies `φ(p.1, p.2 u) = φ(p)` for all `u` in some compact open level
`U` of `GG(𝔸_f)`. Right translation by `u` sends `φ` to `p ↦ φ(p.1, p.2 u)`
(`finiteTranslation_apply_coe`), so the form is a `U`-fixed vector of
`automorphicCharacterFiniteAction`.

## The reduction

`cmHarrisBettiTowerMatsushimaStatement_of_level` applies the general comparison
`SmallLevelGaloisTower.nonempty_levelCohomologyDirectSum_towerEquiv` (module
`Langlands.Shimura.SmallLevelRelativeCohomologyTower`) with:

- the level functor `Φ = cmHarrisInverseOppositeLevel D`, which sends a transporter `b` to the
  arrow with element `(unop b.element)⁻¹` by definition, and whose levels are contained in every
  open subgroup of `GG(𝔸_f)` for suitable `U` (`exists_inverseOpposite_le`);
- for each character `χ`, the representation `automorphicCharacterFiniteAction` on `𝒜_χ`, the
  actions `automorphicCharacterKAction` and `automorphicCharacterLieAction` of the pair
  `archimedeanPair C`, and the coefficients `coefficientCharacterKAction` and
  `coefficientCharacterLieAction` on `W_{χ⁻¹}`; with these data the presheaf
  `levelCohomologyDirectSum` is `cmHarrisAutomorphicLevelCohomology D C ρ i` and the action on
  the summand `(j, χ)` is `automorphicCharacterCohomologyAction`, both by definition;
- the isomorphism `Θ` given by `CMHarrisBettiLevelMatsushimaStatement` for `cmHarrisBettiLevelCohomology D C ρ i`;
- smoothness from `isSmooth_cmHarrisAutomorphicCharacterFiniteAction`, finite dimensionality of
  the complexified Lie algebra from `finite_complexLieAlgebra`, and the existence of small CM
  levels from the instance `CentralSimpleUnitaryData.nonempty_smallLevelCategory`.

The presheaf `cmHarrisComplexBettiLevelCohomology D C ρ I i` of the target statement is, by
definition, the presheaf `complexPiPresheaf (cmHarrisBettiLevelCohomology D C ρ i) I` of the
general comparison.

The module does not prove `CMHarrisBettiLevelMatsushimaStatement`; it shows that this
statement implies `CMHarrisBettiTowerMatsushimaStatement`.
